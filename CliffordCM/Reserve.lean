import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Rows with prescribed trivial projections

An infinite group can supply one distinct row in the kernel of each
requested map to a finite group, while keeping a full-sized reserve.
-/

namespace CliffordCM

open Cardinal Function Set

universe u

private theorem fresh_kernel {G H A : Type u} [Group G] [Infinite G] [Group H] [Finite H]
    (p : G →* H) (ha : #A < #G) (old : A → G) :
    ∃ x : G, p x = 1 ∧ ∀ i, x ≠ old i := by
  classical
  -- If the old rows exhaust the kernel, finitely many translates exhaust G.
  by_contra h
  have cover (x : G) (hx : p x = 1) : ∃ i, x = old i := by
    by_contra hn
    exact h ⟨x, hx, fun i e => hn ⟨i, e⟩⟩
  let r : H → G := invFun p
  have onto : Surjective (fun z : A × H => old z.1 * r z.2) := by
    intro g
    have he : p (r (p g)) = p g := invFun_eq ⟨g, rfl⟩
    obtain ⟨i, hi⟩ := cover (g * (r (p g))⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel])
    exact ⟨(i, p g), by change old i * r (p g) = g; rw [← hi, inv_mul_cancel_right]⟩
  have small : #(A × H) < #G := by
    rw [mk_prod, lift_id, lift_id]
    exact Cardinal.mul_lt_of_lt (aleph0_le_mk G) ha (mk_lt_aleph0.trans_le (aleph0_le_mk G))
  exact (not_le_of_gt small) (mk_le_of_surjective onto)

/-- The rows `d i` project to the identity in their respective finite groups.
The rows `k g` form a disjoint copy of the whole group. -/
theorem reserve {G I : Type u} [Group G] [Infinite G] (h : Nonempty (I ↪ G))
    (F : I → Type u) [∀ i, Group (F i)] [∀ i, Finite (F i)] (p : ∀ i, G →* F i) :
    ∃ (d : I → G) (k : G → G), Injective d ∧ Injective k ∧
      (∀ i g, d i ≠ k g) ∧ ∀ i, p i (d i) = 1 := by
  classical
  let P : I ⊕ G → G → Prop := Sum.elim (fun i x => p i x = 1) (fun _ _ => True)
  have fresh (q : I ⊕ G) {A : Type u} (ha : #A < #G) (old : A → G) :
      ∃ x : G, P q x ∧ ∀ i, x ≠ old i := by
    rcases q with i | g
    · exact fresh_kernel (p i) ha old
    · have hn : ¬ Surjective old :=
        fun ho => (not_le_of_gt ha) (mk_le_of_surjective ho)
      obtain ⟨x, hx⟩ := not_forall.mp hn
      exact ⟨x, trivial, fun i e => hx ⟨i, e.symm⟩⟩
  let J := (#G).ord.toType
  have eq : #J = #(I ⊕ G) := by
    have hi : #I ≤ #G := mk_le_of_injective h.some.injective
    simp only [J, mk_ord_toType, mk_sum, lift_id, Cardinal.add_eq_right (aleph0_le_mk G) hi]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let step (j : J) (earlier : ∀ l : J, l < j → G) :=
    (fresh (e j) (mk_Iio_ord_toType j) (fun l => earlier l.val l.property)).choose
  let wf : WellFounded (fun i j : J => i < j) := wellFounded_lt
  let a := wf.fix (C := fun _ => G) step
  have issued (j : J) : P (e j) (a j) ∧ ∀ l : Iio j, a j ≠ a l.val := by
    have hj : a j = step j (fun l _ => a l) := wf.fix_eq step j
    rw [hj]
    exact (fresh (e j) (mk_Iio_ord_toType j) (fun l => a l.val)).choose_spec
  have ha : Injective a := by
    intro i j he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact ((issued j).2 ⟨i, hlt⟩ he.symm).elim
    · exact heq
    · exact ((issued i).2 ⟨j, hgt⟩ he).elim
  let f := a ∘ e.symm
  have hf : Injective f := ha.comp e.symm.injective
  refine ⟨f ∘ Sum.inl, f ∘ Sum.inr, hf.comp Sum.inl_injective,
    hf.comp Sum.inr_injective, fun i g he => ?_, fun i => ?_⟩
  · cases hf he
  · have hi := (issued (e.symm (.inl i))).1
    rw [e.apply_symm_apply] at hi
    exact hi

end CliffordCM
