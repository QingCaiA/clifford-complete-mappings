import Mathlib.Data.Countable.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Monotone.Basic

/-!
# Simultaneous placement on countably many finite blocks

Requests enumerate both blocks to fill and required rows to use.
Each step adds at most one block, leaving all earlier choices unchanged.
-/

namespace CliffordCM

open Function Set

universe u

private structure Block {B R : Type u} (X : B → Type u)
    (T : (b : B) → R → X b → X b → Prop) where
  b : B
  f : X b → R
  p : Equiv.Perm (X b)
  inj : Injective f
  ok : ∀ y, T b (f y) y (p y)

section

variable {B R : Type u} {X : B → Type u} {T : (b : B) → R → X b → X b → Prop}

private def Safe (s : Set (Block X T)) : Prop :=
  ∀ U ∈ s, ∀ V ∈ s, (U.b = V.b ∨ ∃ y z, U.f y = V.f z) → U = V

private def rows (s : Set (Block X T)) : Set R := ⋃ U ∈ s, range U.f

private theorem safe_insert {s : Set (Block X T)} (hs : Safe s)
    (U : Block X T) (hb : U.b ∉ Block.b '' s) (hr : ∀ y, U.f y ∉ rows s) :
    Safe (insert U s) := by
  have sep (V : Block X T) (hV : V ∈ s) :
      ¬ (U.b = V.b ∨ ∃ y z, U.f y = V.f z) := by
    rintro (e | ⟨y, z, e⟩)
    · exact hb ⟨V, hV, e.symm⟩
    · exact hr y (mem_biUnion hV ⟨z, e.symm⟩)
  intro V hV W hW h
  rcases mem_insert_iff.mp hV with rfl | hv <;> rcases mem_insert_iff.mp hW with rfl | hw
  · rfl
  · exact (sep _ hw h).elim
  · apply (sep _ hv _).elim
    rcases h with e | ⟨y, z, e⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨z, y, e.symm⟩
  · exact hs V hv W hw h

private def Met (M : R → Prop) (s : Set (Block X T)) (q : Option (B ⊕ R)) : Prop :=
  q.elim True (Sum.elim (fun b => b ∈ Block.b '' s) (fun r => M r → r ∈ rows s))

end

/-- Place a permutation of the symbols on each block, respecting the table `T`.
The row used by each column must be globally unique, and each row marked
by `M` must occur. The extension tests involve only finite forbidden sets. -/
theorem place {B R : Type u} [Countable B] [Countable R] (X : B → Type u)
    [∀ b, Finite (X b)] (M : R → Prop) (T : (b : B) → R → X b → X b → Prop)
    (fill : ∀ b (s : Set R), s.Finite → ∃ (f : X b → R) (p : Equiv.Perm (X b)),
      Injective f ∧ ∀ y, f y ∉ s ∧ T b (f y) y (p y))
    (absorb : ∀ r, M r → ∀ (s : Set R) (t : Set B), s.Finite → t.Finite → r ∉ s →
      ∃ b, b ∉ t ∧ ∃ (f : X b → R) (p : Equiv.Perm (X b)),
        Injective f ∧ (∀ y, f y ∉ s ∧ T b (f y) y (p y)) ∧ r ∈ range f) :
    ∃ (f : (b : B) → X b → R) (p : (b : B) → Equiv.Perm (X b)),
      Injective (fun w : Sigma X => f w.1 w.2) ∧
      (∀ b y, T b (f b y) y (p b y)) ∧ ∀ r, M r → ∃ b y, f b y = r := by
  classical
  let State := {s : Set (Block X T) // s.Finite ∧ Safe s}
  have step (q : Option (B ⊕ R)) (s : State) :
      ∃ t : State, s.val ⊆ t.val ∧ Met M t.val q := by
    have hs : (rows s.val).Finite := s.property.1.biUnion fun U _ => finite_range U.f
    by_cases hq : Met M s.val q
    · exact ⟨s, Subset.rfl, hq⟩
    rcases q with _ | (b | r)
    · exact (hq trivial).elim
    · obtain ⟨f, p, hi, h⟩ := fill b (rows s.val) hs
      let U : Block X T := ⟨b, f, p, hi, fun y => (h y).2⟩
      exact ⟨⟨insert U s.val, s.property.1.insert _,
          safe_insert s.property.2 U hq (fun y => (h y).1)⟩,
        subset_insert _ _, U, mem_insert _ _, rfl⟩
    · change ¬ (M r → r ∈ rows s.val) at hq
      obtain ⟨hm, hr⟩ := Classical.not_imp.mp hq
      obtain ⟨b, hb, f, p, hi, h, hf⟩ :=
        absorb r hm _ _ hs (s.property.1.image Block.b) hr
      let U : Block X T := ⟨b, f, p, hi, fun y => (h y).2⟩
      exact ⟨⟨insert U s.val, s.property.1.insert _,
          safe_insert s.property.2 U hb (fun y => (h y).1)⟩,
        subset_insert _ _, fun _ => mem_biUnion (mem_insert U s.val) hf⟩
  choose next hnext using step
  obtain ⟨q, hq⟩ := exists_surjective_nat (Option (B ⊕ R))
  let a : ℕ → State := Nat.rec ⟨∅, finite_empty, by intro U hU; cases hU⟩
    (fun n s => next (q n) s)
  have mono : Monotone (fun n => (a n).val) :=
    monotone_nat_of_le_succ (fun n => (hnext (q n) (a n)).1)
  let s := ⋃ n, (a n).val
  have sub (n : ℕ) : (a n).val ⊆ s := subset_iUnion (fun n => (a n).val) n
  have hs : Safe s := by
    intro U hU V hV h
    obtain ⟨i, hi⟩ := mem_iUnion.mp hU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hV
    exact (a (max i j)).property.2 U (mono (le_max_left i j) hi)
      V (mono (le_max_right i j) hj) h
  have get (b : B) : ∃ (f : X b → R) (p : Equiv.Perm (X b)) (hi : Injective f)
      (h : ∀ y, T b (f y) y (p y)), (⟨b, f, p, hi, h⟩ : Block X T) ∈ s := by
    obtain ⟨n, hn⟩ := hq (some (.inl b))
    have h : Met M (a (n+1)).val (q n) := (hnext _ (a n)).2
    rw [hn] at h
    obtain ⟨⟨c, f, p, hi, ht⟩, hc, rfl⟩ := h
    exact ⟨f, p, hi, ht, sub (n+1) hc⟩
  choose f p hi ht hm using get
  let U (b : B) : Block X T := ⟨b, f b, p b, hi b, ht b⟩
  refine ⟨f, p, ?_, ht, ?_⟩
  · rintro ⟨b,y⟩ ⟨c,z⟩ e
    have eq : b = c :=
      congrArg Block.b (hs (U b) (hm b) (U c) (hm c) (.inr ⟨y, z, e⟩))
    subst c
    exact congrArg (Sigma.mk b) (hi b e)
  · intro r hr
    obtain ⟨n, hn⟩ := hq (some (.inr r))
    have h : Met M (a (n+1)).val (q n) := (hnext _ (a n)).2
    rw [hn] at h
    obtain ⟨V, hV, hv⟩ := mem_iUnion₂.mp (h hr)
    have eq := hs V (sub (n+1) hV) (U V.b) (hm V.b) (.inl rfl)
    refine ⟨V.b, ?_⟩
    change r ∈ range (U V.b).f
    rw [← eq]
    exact hv

end CliffordCM
