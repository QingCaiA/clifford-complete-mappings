import CliffordCM.Criterion

namespace CliffordCM
open Function Set
universe u
variable {E : Type u} [PartialOrder E] {G : E → Type u} [∀ e, Group (G e)]

private noncomputable def vertical (a : E) (ha : Infinite (G a)) (n : ℤ) : Point G :=
  ⟨a,1,n,fun f => (ha.not_finite f).elim⟩

theorem through_between {a b e : E} (ha : Infinite (G a)) (hb : Infinite (G b))
    (l : a < e) (r : e < b) : Through G e := by
  let c (n : ℤ) := if n < 0 then vertical a ha n else
    if n = 0 then base G e else vertical b hb n
  refine ⟨c,⟨0,by simp [c]⟩,fun n => ?_⟩
  by_cases h : n < -1
  · simp only [c,if_pos (show n < 0 by omega),if_pos (show n+1 < 0 by omega)]
    exact .inr ⟨rfl,show n < n+1 by omega⟩
  by_cases k : n = -1
  · subst n
    simp [c]
    exact .inl l
  by_cases u : n = 0
  · subst n
    simp [c]
    exact .inl r
  simp only [c,if_neg (show ¬ n < 0 by omega),if_neg (show ¬ n+1 < 0 by omega),
    if_neg u,if_neg (show n+1 ≠ 0 by omega)]
  exact .inr ⟨rfl,show n < n+1 by omega⟩

/-- When there are only finitely many levels, an obstruction requires
infinite groups on both sides. -/
theorem finite_levels [Finite E] (T : Table G) :
    HasCM T.mul ↔ ∀ e, Bad G e → ∃ a b, Infinite (G a) ∧ Infinite (G b) ∧ a < e ∧ e < b := by
  constructor
  · intro h e he
    obtain ⟨L⟩ := layout_of_cover (necessary T h)
    obtain ⟨i,hi⟩ := L.cover e he
    obtain ⟨a,_,ha,lt⟩ := (L.down i e he.1 hi).resolve_right (Set.toFinite _).not_infinite
    obtain ⟨b,_,hb,gt⟩ := (L.up i e he.1 hi).resolve_right (Set.toFinite _).not_infinite
    exact ⟨a,b,ha,hb,lt,gt⟩
  · intro h
    apply (countable_bad T (Set.to_countable _)).mpr
    intro e he
    obtain ⟨a,b,ha,hb,lt,gt⟩ := h e he
    exact through_between ha hb lt gt

theorem three_levels {H : Fin 3 → Type} [∀ i, Group (H i)]
    (T : Table H) (middle : Bad H 1) :
    HasCM T.mul ↔ Infinite (H 0) ∧ Infinite (H 2) := by
  rw [finite_levels]
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,lt,gt⟩ := h 1 middle
    have ea : a = 0 := by omega
    have eb : b = 2 := by omega
    exact ⟨ea ▸ ha,eb ▸ hb⟩
  · rintro ⟨ha,hb⟩ e he
    have ne : e ≠ 0 := fun eq => ha.not_finite (eq ▸ he.1)
    have ne' : e ≠ 2 := fun eq => hb.not_finite (eq ▸ he.1)
    exact ⟨0,2,ha,hb,by omega,by omega⟩

end CliffordCM
