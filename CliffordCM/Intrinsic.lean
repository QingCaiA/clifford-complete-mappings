import CliffordCM.Criterion

/-! Deriving the required layers from regularity and central idempotents. -/
namespace CliffordCM

open Function Set
universe u
variable {S : Type u} [Semigroup S]

structure Clifford (S : Type u) [Semigroup S] : Prop where
  regular : ∀ x : S, ∃ y, x*y*x = x
  central : ∀ e : S, e*e = e → ∀ x, e*x = x*e

variable (C : Clifford S)

include C in
private theorem inverse_pair (x : S) : ∃ y, x*y*x = x ∧ y*x*y = y := by
  obtain ⟨b,h⟩ := C.regular x
  refine ⟨b*x*b,?_,?_⟩
  · rw [← mul_assoc,← mul_assoc,h,h]
  · simp only [mul_assoc]
    have f (z : S) : x*(b*(x*z)) = x*z := by rw [← mul_assoc b,← mul_assoc,← mul_assoc,h]
    rw [f,f]

noncomputable def back (x : S) := (inverse_pair C x).choose
noncomputable def unitAt (x : S) := x * back C x

private theorem act (x : S) : unitAt C x * x = x :=
  (inverse_pair C x).choose_spec.1

private theorem idem (x : S) : unitAt C x * unitAt C x = unitAt C x := by
  change unitAt C x * (x * back C x) = _
  rw [← mul_assoc, act]
  rfl

private theorem commute (x y : S) : unitAt C x * y = y * unitAt C x :=
  C.central _ (idem C x) _

private theorem rev (x : S) : back C x * x = unitAt C x := by
  let y := back C x
  have hy : y*x*y = y := (inverse_pair C x).choose_spec.2
  have hi : y*x*(y*x) = y*x := by rw [← mul_assoc,hy]
  have a : y*x*(x*y) = x*y := by
    rw [← mul_assoc,C.central _ hi,← mul_assoc]
    exact congrArg (· * y) (act C x)
  have b : x*y*(y*x) = y*x := by
    change unitAt C x * (y*x) = _
    rw [← mul_assoc,commute C x y]
    exact congrArg (· * x) (by change y*(x*y) = y; rwa [← mul_assoc])
  exact b.symm.trans ((commute C x (y*x)).trans a)

/-- A local identity is determined by acting as a left identity and
belonging to the principal right ideal. -/
private theorem identify (x e : S) (h : e*x = x) (k : ∃ y, x*y = e) :
    unitAt C x = e := by
  obtain ⟨y,rfl⟩ := k
  have a : unitAt C x * (x*y) = x*y := by rw [← mul_assoc,act]
  have b : x*y*unitAt C x = unitAt C x := by
    change x*y*(x*back C x) = _
    rw [← mul_assoc,h]
    rfl
  exact b.symm.trans ((commute C _ _).symm.trans a)

theorem unit_mul (x y : S) : unitAt C (x*y) = unitAt C x * unitAt C y := by
  apply identify
  · rw [mul_assoc,← mul_assoc (unitAt C y),commute C y x,mul_assoc x,act,← mul_assoc,act]
  · refine ⟨back C y * back C x,?_⟩
    rw [← mul_assoc,mul_assoc x y]
    change x * unitAt C y * back C x = _
    rw [← commute C y x,mul_assoc,commute C y]
    rfl

private theorem unit_back (x : S) : unitAt C (back C x) = unitAt C x := by
  refine identify C _ _ ?_ ⟨x,rev C x⟩
  rw [commute]
  change back C x * (x * back C x) = _
  rw [← mul_assoc]
  exact (inverse_pair C x).choose_spec.2

structure Level (C : Clifford S) where
  val : S
  idempotent : val * val = val

noncomputable instance levelOrder : PartialOrder (Level C) where
  le a b := a.val * b.val = a.val
  le_refl a := a.idempotent
  le_trans a b c hab hbc := by
    change a.val * b.val = a.val at hab
    change b.val * c.val = b.val at hbc
    calc
      _ = a.val * b.val * c.val := by rw [hab]
      _ = _ := by rw [mul_assoc,hbc,hab]
  le_antisymm a b hab hba := by
    have he := Eq.trans (Eq.symm (show a.val*b.val = a.val from hab))
      ((C.central _ a.idempotent _).trans hba)
    cases a; cases b; cases he; rfl

def Layer (e : Level C) := {x : S // unitAt C x = e.val}

private theorem unit_id (e : Level C) : unitAt C e.val = e.val :=
  identify C _ _ e.idempotent ⟨e.val,e.idempotent⟩

noncomputable instance layerGroup (e : Level C) : Group (Layer C e) where
  one := ⟨e.val,unit_id C e⟩
  mul x y := ⟨x.val * y.val,by rw [unit_mul,x.property,y.property,e.idempotent]⟩
  inv x := ⟨back C x.val,(unit_back C _).trans x.property⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext ((congrArg (· * a.val) a.property.symm).trans (act C a.val))
  mul_one a := Subtype.ext ((C.central _ e.idempotent a.val).symm.trans
    ((congrArg (· * a.val) a.property.symm).trans (act C a.val)))
  inv_mul_cancel a := Subtype.ext ((rev C a.val).trans a.property)

private noncomputable def decode : Sigma (Layer C) ≃ S where
  toFun x := x.2.val
  invFun x := ⟨⟨unitAt C x,idem C x⟩,x,rfl⟩
  left_inv := by
    rintro ⟨⟨e,h⟩,x,hx⟩
    change unitAt C x = e at hx
    subst e
    rfl
  right_inv _ := rfl

private noncomputable def restrictTo {a b : Level C} (h : b < a) :
    Layer C a →* Layer C b where
  toFun x := ⟨b.val * x.val,by rw [unit_mul,unit_id,x.property]; exact h.le⟩
  map_one' := Subtype.ext (show b.val * a.val = b.val from h.le)
  map_mul' x y := by
    apply Subtype.ext
    change b.val * (x.val*y.val) = b.val * x.val * (b.val * y.val)
    rw [← mul_assoc (b.val*x.val),mul_assoc b.val x.val b.val,
      ← C.central _ b.idempotent x.val,← mul_assoc b.val b.val,b.idempotent,mul_assoc]

noncomputable def intrinsicTable : Table (Layer C) where
  mul x y := (decode C).symm (decode C x * decode C y)
  left x y := by
    change unitAt C (x.2.val*y.2.val) * x.1.val = unitAt C (x.2.val*y.2.val)
    rw [unit_mul,x.2.property,y.2.property,mul_assoc,← C.central _ x.1.idempotent,
      ← mul_assoc,x.1.idempotent]
  right x y := by
    change unitAt C (x.2.val*y.2.val) * y.1.val = unitAt C (x.2.val*y.2.val)
    rw [unit_mul,y.2.property,mul_assoc,y.1.idempotent]
  same e x y := by
    apply (decode C).injective
    rw [Equiv.apply_symm_apply]
    rfl
  proj := restrictTo C
  upper := by
    intro a b h x y
    apply (decode C).injective
    rw [Equiv.apply_symm_apply]
    change x.val*y.val = (b.val*x.val)*y.val
    rw [C.central _ b.idempotent,mul_assoc]
    exact congrArg (x.val * ·) ((act C y.val).symm.trans (congrArg (· * y.val) y.property))

omit [Semigroup S] in
theorem transport {A : Type u} (m : A → A → A) (n : S → S → S) (e : A ≃ S)
    (h : ∀ x y, e (m x y) = n (e x) (e y)) : HasCM m → HasCM n := by
  rintro ⟨f,hf,hg⟩
  refine ⟨e ∘ f ∘ e.symm,e.bijective.comp (hf.comp e.symm.bijective),?_⟩
  have eq : (fun x => n x ((e ∘ f ∘ e.symm) x)) = e ∘ (fun y => m y (f y)) ∘ e.symm := by
    funext x
    simp only [comp_apply,h,Equiv.apply_symm_apply]
  rw [eq]
  exact e.bijective.comp (hg.comp e.symm.bijective)

/-- Direct classification for regular semigroups with central idempotents. -/
theorem clifford_iff : HasCM (fun x y : S => x*y) ↔ Cover (Layer C) := by
  rw [← criterion (intrinsicTable C)]
  constructor
  · apply transport _ _ (decode C).symm
    intro x y
    change _ = (decode C).symm
      (decode C ((decode C).symm x) * decode C ((decode C).symm y))
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · apply transport _ _ (decode C)
    exact fun x y => (decode C).apply_symm_apply _

end CliffordCM
