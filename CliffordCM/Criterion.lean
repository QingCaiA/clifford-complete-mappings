import CliffordCM.Necessary
import CliffordCM.Assemble

namespace CliffordCM
open Function Set
universe u
variable {E : Type u} [PartialOrder E] {G : E → Type u} [∀ e, Group (G e)]

/-- Arbitrary cardinalities, with no assumption on the maps between levels. -/
theorem criterion (T : Table G) : HasCM T.mul ↔ Cover G :=
  ⟨necessary T,sufficient T⟩

theorem same_layers (T U : Table G) : HasCM T.mul ↔ HasCM U.mul :=
  (criterion T).trans (criterion U).symm

def Through (G : E → Type u) [∀ e, Group (G e)] (e : E) : Prop :=
  ∃ c : ℤ → Point G, base G e ∈ range c ∧ ∀ n, Rise (c n) (c (n+1))

theorem countable_bad (T : Table G) (hc : {e | Bad G e}.Countable) :
    HasCM T.mul ↔ ∀ e, Bad G e → Through G e := by
  rw [criterion]
  constructor
  · rintro ⟨ι,c,_,hs,hit⟩ e he
    obtain ⟨⟨i,n⟩,h⟩ := hit e he
    exact ⟨fun m => c (i,m),⟨n,h⟩,hs i⟩
  · intro h
    have r := countable_cover_iff (Rise (G := G)) rise_irr rise_trans _
      (hc.image (base G))
    obtain ⟨t,sub,hp⟩ := r.mpr (by rintro _ ⟨e,he,rfl⟩; exact h e he)
    obtain ⟨ι,c,step⟩ := (rising_perm_iff_chains
      (fun x y : t => Rise x.val y.val) (fun x => rise_irr _) rise_trans).mp hp
    refine ⟨ι,fun v => (c v).val,Subtype.val_injective.comp c.injective,step,?_⟩
    intro e he
    obtain ⟨v,hv⟩ := c.surjective ⟨base G e,sub ⟨e,he,rfl⟩⟩
    exact ⟨v,congrArg Subtype.val hv⟩

theorem countable_finite [Countable E] [∀ e, Finite (G e)] (T : Table G) :
    HasCM T.mul ↔ ∀ e, Bad G e → ∃ c : ℤ → E, e ∈ range c ∧ StrictMono c := by
  rw [countable_bad T (Set.to_countable _)]
  constructor
  · intro h e he
    obtain ⟨c,⟨n,hn⟩,step⟩ := h e he
    refine ⟨fun m => (c m).e,⟨n,congrArg Point.e hn⟩,strictMono_int_of_lt_succ ?_⟩
    intro j
    apply lt_of_le_of_ne (rise_le (step j))
    intro eq
    have h' : c j = c (j+1) := (finite_point _ inferInstance).trans
      ((congrArg (base G) eq).trans (finite_point _ inferInstance).symm)
    exact rise_irr _ (by simpa only [h'] using step j)
  · intro h e he
    obtain ⟨c,⟨n,hn⟩,step⟩ := h e he
    exact ⟨base G ∘ c,⟨n,congrArg (base G) hn⟩,fun j => .inl (step (show j < j+1 by omega))⟩

end CliffordCM
