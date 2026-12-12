import CliffordCM.Basic
import CliffordCM.Transfer
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace CliffordCM
open Function Set
universe u
variable {E : Type u} [PartialOrder E] {G : E → Type u} [∀ e, Group (G e)]

private theorem plenty {X R : Type u} [Finite X] {s : Set R} (hs : s.Infinite)
    (t : Set R) (ht : t.Finite) :
    ∃ f : X → R, Injective f ∧ ∀ y, f y ∉ t ∧ f y ∈ s := by
  have h := hs.diff ht
  obtain ⟨a,ha⟩ := Countable.exists_injective_nat X
  let e := h.natEmbedding _
  exact ⟨fun x => (e (a x)).val, Subtype.val_injective.comp (e.injective.comp ha),
    fun x => ⟨(e (a x)).2.2, (e (a x)).2.1⟩⟩

/-- Sending one prescribed row to column 1 costs at most one extra local row.
All remaining columns use distinct rows acting as the identity. -/
private theorem swapBlock {X R : Type u} [Group X] [Finite X]
    (T : R → X → X → Prop) (a : X) (r q : R) (t : Set R)
    (ht : t.Finite) (hr : r ∉ t) (hq : q ∉ t) (ne : r ≠ q)
    (ha : T r 1 a) (hb : T q a 1)
    (supply : {v | ∀ y, T v y y}.Infinite) :
    ∃ (f : X → R) (p : Equiv.Perm X), Injective f ∧
      (∀ y, f y ∉ t ∧ T (f y) y (p y)) ∧ r ∈ range f := by
  classical
  obtain ⟨d,hd,hh⟩ := plenty (X := X) supply (insert r (insert q t)) ((ht.insert q).insert r)
  have dr (y) : d y ≠ r := fun e => (hh y).1 (mem_insert_iff.mpr (.inl e))
  have dq (y) : d y ≠ q := fun e => (hh y).1 (mem_insert_iff.mpr (.inr (mem_insert_iff.mpr (.inl e))))
  let f (y : X) := if y = 1 then r else if y = a then q else d y
  refine ⟨f, Equiv.swap 1 a, ?_, ?_, 1, if_pos rfl⟩
  · intro y z eq
    unfold f at eq
    split_ifs at eq <;> first
    | exact hd eq
    | exact (dr _ eq).elim
    | exact (dq _ eq).elim
    | exact (dr _ eq.symm).elim
    | exact (dq _ eq.symm).elim
    | exact (ne eq).elim
    | exact (ne eq.symm).elim
    | subst_vars; rfl
  · intro y
    by_cases h : y = 1
    · subst y
      simpa [f] using And.intro hr ha
    by_cases k : y = a
    · subst y
      simpa [f,h] using And.intro hq hb
    rw [Equiv.swap_apply_of_ne_of_ne h k, show f y = d y by simp [f,h,k]]
    exact ⟨fun m => (hh y).1 (by simp [m]), (hh y).2 y⟩

/-- A countable family of finite layers. Rows in A are available only to
this family. Each mandatory row must have infinitely many lower targets. -/
theorem finitePlacement (T : Table G) (B : Set E) (A : Set (Sigma G))
    (M : Sigma G → Prop) (cb : B.Countable) (ca : A.Countable)
    (fin : ∀ b ∈ B, Finite (G b))
    (inside : ∀ x : Sigma G, x.1 ∈ B → x ∈ A)
    (supply : ∀ b ∈ B, {x | x ∈ A ∧ ∀ y : G b, T.mul x ⟨b,y⟩ = ⟨b,y⟩}.Infinite)
    (lower : ∀ r ∈ A, M r → {b | b ∈ B ∧ b < r.1}.Infinite) :
    ∃ (f : (b : B) → G b.val → Sigma G) (p : (b : B) → Equiv.Perm (G b.val)),
      Injective (fun w : Σ b : B, G b.val => f w.1 w.2) ∧
      (∀ b y, f b y ∈ A ∧ T.mul (f b y) ⟨b.val,y⟩ = ⟨b.val,p b y⟩) ∧
      ∀ r ∈ A, M r → ∃ b y, f b y = r := by
  classical
  let X (b : B) := G b.val
  haveI : ∀ b, Finite (X b) := fun b => fin _ b.property
  haveI : Countable B := cb
  haveI : Countable A := ca
  let P (b : B) (r : A) (y z : X b) := T.mul r.val ⟨b.val,y⟩ = ⟨b.val,z⟩
  have sup (b : B) : {r : A | ∀ y, P b r y y}.Infinite := by
    intro hf
    apply supply _ b.property
    exact (hf.image Subtype.val).subset (fun x hx => ⟨⟨x,hx.1⟩, hx.2, rfl⟩)
  have fill (b : B) (s : Set A) (hs : s.Finite) :
      ∃ (f : X b → A) (p : Equiv.Perm (X b)), Injective f ∧
        ∀ y, f y ∉ s ∧ P b (f y) y (p y) := by
    obtain ⟨f,hi,h⟩ := plenty (X := X b) (sup b) s hs
    exact ⟨f,Equiv.refl _,hi,fun y => ⟨(h y).1,(h y).2 y⟩⟩
  have absorb (r : A) (hr : M r.val) (s : Set A) (t : Set B)
      (hs : s.Finite) (ht : t.Finite) (rs : r ∉ s) :
      ∃ b, b ∉ t ∧ ∃ (f : X b → A) (p : Equiv.Perm (X b)), Injective f ∧
        (∀ y, f y ∉ s ∧ P b (f y) y (p y)) ∧ r ∈ range f := by
    let bad := (Subtype.val '' t) ∪ ((fun v : A => v.val.1) '' s)
    have hb : bad.Finite := (ht.image _).union (hs.image _)
    obtain ⟨e,⟨he,lt⟩,out⟩ := ((lower r.val r.property hr).diff hb).nonempty
    let b : B := ⟨e,he⟩
    let a := T.proj lt r.val.2
    let q : A := ⟨⟨e,a⁻¹⟩, inside _ he⟩
    refine ⟨b, fun m => out (.inl ⟨b,m,rfl⟩), ?_⟩
    apply swapBlock (P b) a r q s hs rs (fun m => out (.inr ⟨q,m,rfl⟩)) _ _ _ (sup b)
    · exact fun eq => lt.ne (congrArg (fun v : A => v.val.1) eq.symm)
    · change T.mul ⟨r.val.1,r.val.2⟩ ⟨e,1⟩ = ⟨e,a⟩
      rw [T.upper lt,mul_one]
    · change T.mul ⟨e,a⁻¹⟩ ⟨e,a⟩ = ⟨e,1⟩
      rw [T.same,inv_mul_cancel]
  obtain ⟨f,p,hi,h,hm⟩ := place X (fun r : A => M r.val) P fill absorb
  refine ⟨fun b y => (f b y).val,p,Subtype.val_injective.comp hi,
    fun b y => ⟨(f b y).property,h b y⟩,fun r hr mr => ?_⟩
  obtain ⟨b,y,eq⟩ := hm ⟨r,hr⟩ mr
  exact ⟨b,y,congrArg Subtype.val eq⟩

end CliffordCM
