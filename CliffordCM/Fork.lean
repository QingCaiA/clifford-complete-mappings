import CliffordCM.Intrinsic
import Mathlib.Order.Lattice

namespace CliffordCM
open Function Set
universe u
variable {A : Type u}

/-- Integer levels with level zero replaced by an antichain. -/
structure Fork (A : Type u) where
  z : ℤ
  a : Option A
  flag : a = none ↔ z ≠ 0

private theorem same_rank {x y : Fork A} (h : x.z = y.z) (n : x.z ≠ 0) : x = y := by
  have e := (x.flag.mpr n).trans (y.flag.mpr (h ▸ n)).symm
  cases x; cases y; cases h; cases e; rfl

noncomputable instance forkOrder : PartialOrder (Fork A) where
  le x y := x = y ∨ x.z < y.z
  lt x y := x.z < y.z
  le_refl _ := .inl rfl
  le_trans _ _ _ := by
    rintro (rfl|h) k
    · exact k
    rcases k with rfl|k
    · exact .inr h
    exact .inr (lt_trans h k)
  le_antisymm x y h k := by
    rcases h with h|h
    · exact h
    exact k.elim Eq.symm (fun lt => (lt_asymm h lt).elim)
  lt_iff_le_not_le x y := by
    refine ⟨fun h => ⟨.inr h,?_⟩,fun h => h.1.resolve_left (fun eq => h.2 (.inl eq.symm))⟩
    rintro (rfl|k)
    · exact lt_irrefl _ h
    exact lt_asymm h k

noncomputable def line (a : A) (z : ℤ) : Fork A :=
  ⟨z,if z = 0 then some a else none,by by_cases h : z = 0 <;> simp [h]⟩

private noncomputable def below : Fork A := ⟨-1,none,by simp⟩

private theorem tied {x y : Fork A} (h : ¬ x ≤ y) (k : ¬ y ≤ x) :
    x.z = 0 ∧ y.z = 0 := by
  have eq : x.z = y.z := le_antisymm (le_of_not_gt fun l => k (.inr l)) (le_of_not_gt fun l => h (.inr l))
  have hz : x.z = 0 := Classical.byContradiction fun n => h (le_of_eq (same_rank eq n))
  exact ⟨hz,eq.symm.trans hz⟩

noncomputable instance forkMeet : SemilatticeInf (Fork A) := by
  classical
  refine { forkOrder with
    inf := fun x y => if x ≤ y then x else if y ≤ x then y else below
    inf_le_left := ?_
    inf_le_right := ?_
    le_inf := ?_ }
  · intro x y
    split_ifs with h k
    · exact le_rfl
    · exact k
    exact Or.inr (show (-1:ℤ) < x.z by rw [(tied h k).1]; decide)
  · intro x y
    split_ifs with h k
    · exact h
    · exact le_rfl
    exact Or.inr (show (-1:ℤ) < y.z by rw [(tied h k).2]; decide)
  · intro a x y ax ay
    split_ifs with h k
    · exact ax
    · exact ay
    have lt : a.z < x.z := (show a < x from lt_of_le_of_ne ax (fun eq => h (eq ▸ ay)))
    have z := (tied h k).1
    rcases lt_or_eq_of_le (show a.z ≤ -1 by omega) with l|l
    · exact Or.inr l
    exact le_of_eq (same_rank (y := below) l (by omega))

variable {X : Type u} [Group X]

noncomputable def productTable (E X : Type u) [SemilatticeInf E] [Group X] :
    Table (fun _ : E => X) where
  mul s t := ⟨s.1 ⊓ t.1,s.2*t.2⟩
  left _ _ := inf_le_left
  right _ _ := inf_le_right
  same e x y := by simp only [inf_idem]
  proj _ := MonoidHom.id X
  upper h x y := by simp only [inf_eq_right.mpr h.le]; rfl

section Product
variable (E X : Type u) [SemilatticeInf E] [Group X]

noncomputable instance productSemigroup : Semigroup (Σ _ : E, X) where
  mul := (productTable E X).mul
  mul_assoc x y z := by
    change (⟨x.1 ⊓ y.1 ⊓ z.1,x.2*y.2*z.2⟩ : Σ _ : E, X) =
      ⟨x.1 ⊓ (y.1 ⊓ z.1),x.2*(y.2*z.2)⟩
    rw [inf_assoc,mul_assoc]

theorem productClifford : Clifford (Σ _ : E, X) := by
  constructor
  · rintro ⟨e,x⟩
    refine ⟨⟨e,x⁻¹⟩,?_⟩
    change (⟨e ⊓ e ⊓ e,x*x⁻¹*x⟩ : Σ _ : E, X) = _
    simp
  · rintro ⟨e,x⟩ h ⟨d,y⟩
    have eq : x*x = x := congrArg (fun w : Σ _ : E, X => w.2) h
    have hx : x = 1 := mul_left_cancel (eq.trans (mul_one x).symm)
    change (⟨e ⊓ d,x*y⟩ : Σ _ : E, X) = ⟨d ⊓ e,y*x⟩
    rw [inf_comm,hx,one_mul,mul_one]
end Product

theorem fork_through (X : Type u) [Group X] [Nonempty A] (e : Fork A) :
    Through (fun _ : Fork A => X) e := by
  have eq : ∃ a, line a e.z = e := by
    by_cases h : e.z = 0
    · obtain ⟨z,opt,flag⟩ := e
      change z = 0 at h
      subst z
      cases opt with
      | none => exact (flag.mp rfl rfl).elim
      | some a => exact ⟨a,rfl⟩
    exact ⟨Classical.arbitrary A,same_rank rfl h⟩
  obtain ⟨a,ha⟩ := eq
  exact ⟨fun n => base _ (line a n), ⟨e.z,congrArg (base _) ha⟩,
    fun n => .inl (show n < n+1 by omega)⟩

/-- A distinct successor above every middle point would inject A into ℤ. -/
theorem fork_no_cover [Uncountable A] [Finite X]
    (bad : ¬ HasCM (fun x y : X => x*y)) :
    ¬ Cover (fun _ : Fork A => X) := by
  let G := fun _ : Fork A => X
  rintro ⟨I,c,inj,step,hit⟩
  choose p hp using fun a : A => hit (line a 0) ⟨inferInstance,bad⟩
  let s (v : I × ℤ) := (v.1,v.2+1)
  let q (a : A) := c (s (p a))
  have high (a : A) : 0 < (q a).e.z := by
    have r : Rise (c (p a)) (q a) := step _ _
    rw [hp] at r
    rcases r with lt|h
    · exact lt
    · have z := (q a).ok inferInstance
      exact ((ne_of_gt (show 0 < (q a).z from h.2)) z.2).elim
  have m : Injective (fun a => (q a).e.z) := by
    intro a b h
    have eq := same_rank (x := (q a).e) (y := (q b).e) h (ne_of_gt (high a))
    have u : q a = q b := (finite_point _ inferInstance).trans
      ((congrArg (base G) eq).trans (finite_point _ inferInstance).symm)
    have e : s (p a) = s (p b) := inj u
    have ab : p a = p b := Prod.ext (Prod.mk.inj e).1 (add_right_cancel (Prod.mk.inj e).2)
    have ab' := (hp a).symm.trans ((congrArg c ab).trans (hp b))
    exact Option.some.inj (congrArg (fun w => w.e.a) ab')
  exact not_countable (Function.Injective.countable m)

noncomputable local instance boolGroup : Group Bool where
  mul := Bool.xor
  one := false
  inv x := x
  mul_assoc := Bool.xor_assoc
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  inv_mul_cancel x := by cases x <;> rfl

private theorem xor_bad : ¬ HasCM (fun x y : Bool => x*y) := by
  rintro ⟨f,h,g⟩
  have a := h.1.ne (show false ≠ true by decide)
  have b := g.1.ne (show false ≠ true by decide)
  change false * f false ≠ true * f true at b
  cases he : f false <;> cases ht : f true <;> rw [he,ht] at a b <;>
    first | exact a rfl | exact b rfl

theorem antichain_example (A : Type) [Uncountable A] :
    Clifford (Σ _ : Fork A, Bool) ∧
    (∀ e : Fork A, Bad (fun _ : Fork A => Bool) e ∧ Through (fun _ : Fork A => Bool) e) ∧
    ¬ HasCM (fun x y : (Σ _ : Fork A, Bool) => x*y) :=
  ⟨productClifford _ _, fun e => ⟨⟨inferInstance,xor_bad⟩,fork_through _ e⟩,
    fun h => fork_no_cover (A := A) xor_bad (necessary (productTable (Fork A) Bool) h)⟩

end CliffordCM
