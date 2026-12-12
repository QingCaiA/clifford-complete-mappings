import CliffordCM.Layout
import CliffordCM.Finite

namespace CliffordCM
open Function Set
universe u
variable {E : Type u} [PartialOrder E] {G : E → Type u} [∀ e, Group (G e)]

open Cardinal
variable (T : Table G) (L : Layout G)

/-- For a fixed source level, allocate disjoint countable subsets to the
chains through it. On a finite level we simply allocate the whole group. -/
private theorem distribute (e : E) :
    ∃ D : L.I → Set (G e),
      (∀ i, (D i).Countable) ∧
      (∀ i j x, e ∈ L.onC i → e ∈ L.onC j → x ∈ D i → x ∈ D j → i = j) ∧
      (Finite (G e) → ∀ i x, x ∈ D i) ∧
      (Infinite (G e) →
        (∃ k : G e → G e, Injective k ∧ ∀ x i, k x ∉ D i) ∧
        ∀ i, e ∈ L.onC i → ∀ b ∈ L.onC i, Finite (G b) → ∀ h : b < e,
          {x | x ∈ D i ∧ T.proj h x = 1}.Infinite) := by
  classical
  by_cases fin : Finite (G e)
  · exact ⟨fun _ => univ,fun _ => countable_univ,fun _ _ _ h k _ _ => L.unique fin h k,
      fun _ _ _ => mem_univ _,fun inf => (inf.not_finite fin).elim⟩
  haveI inf : Infinite (G e) := ⟨fin⟩
  let J := {i // e ∈ L.onC i}
  let B (i : L.I) := {b | b ∈ L.onC i ∧ Finite (G b) ∧ b < e}
  haveI small (i : L.I) : Countable (B i) := (L.small i).mono (fun _ h => h.1)
  let A := Σ i : J, B i.val × ℕ
  have size : #A ≤ #(G e) := by
    unfold A
    rw [mk_sigma]
    apply (sum_le_sum _ (fun _ => #(G e)) (fun i => mk_le_aleph0.trans (aleph0_le_mk _))).trans
    rw [Cardinal.sum_const, lift_id, lift_id]
    exact (mul_le_mul' (L.capacity e inf) le_rfl).trans (Cardinal.mul_eq_self
      (aleph0_le_mk (G e))).le
  let F (v : A) := G v.2.1.val
  haveI : ∀ v, Finite (F v) := fun v => v.2.1.property.2.1
  obtain ⟨d,k,hd,hk,sep,proj⟩ := reserve (G := G e) (I := A) size F
    (fun v => T.proj v.2.1.property.2.2)
  let D (i : L.I) := {x | ∃ v : A, v.1.val = i ∧ d v = x}
  refine ⟨D,?_,?_,fun h => (fin h).elim,fun _ =>
    ⟨⟨k,hk,?_⟩,?_⟩⟩
  · intro i
    by_cases hi : e ∈ L.onC i
    · apply (countable_range (fun w : B i × ℕ => d ⟨⟨i,hi⟩,w⟩)).mono
      rintro _ ⟨⟨⟨j,hj⟩,w⟩,rfl,rfl⟩
      exact ⟨w,rfl⟩
    · apply countable_empty.mono
      rintro _ ⟨v,rfl,_⟩
      exact (hi v.1.property).elim
  · rintro _ _ _ _ _ ⟨v,rfl,rfl⟩ ⟨w,rfl,eq⟩
    exact congrArg (fun a : A => a.1.val) (hd eq.symm)
  · rintro x i ⟨v,_,eq⟩
    exact sep v x eq
  · intro i hi b hb hf lt
    let j (n : ℕ) : A := ⟨⟨i,hi⟩,⟨b,hb,hf,lt⟩,n⟩
    have hj : Injective j := fun _ _ h => congrArg (fun v : A => v.2.2) h
    apply (infinite_range_of_injective (hd.comp hj)).mono
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨j n,rfl,rfl⟩,proj (j n)⟩

def part (i : L.I) : Set E := {e | e ∈ L.onC i ∧ Finite (G e)}
def escape (e : E) : Prop :=
  ∃ i, e ∈ L.onC i ∧ ∃ d ∈ L.onC i, Infinite (G d) ∧ d < e

theorem zones :
    ∃ A : L.I → Set (Sigma G), (∀ i, (A i).Countable) ∧
      (∀ i j x, x ∈ A i → x ∈ A j → i = j) ∧
      (∀ i (x : Sigma G), Finite (G x.1) → (x ∈ A i ↔ x.1 ∈ L.onC i)) ∧
      (∀ e, Infinite (G e) → ∃ k : G e → G e, Injective k ∧ ∀ x i, ⟨e,k x⟩ ∉ A i) ∧
      ∀ i b, b ∈ part L i →
        {x | x ∈ A i ∧ ∀ y : G b, T.mul x ⟨b,y⟩ = ⟨b,y⟩}.Infinite := by
  classical
  choose D sm dis allD rest using distribute T L
  let A (i : L.I) := {x : Sigma G | x.1 ∈ L.onC i ∧ x.2 ∈ D x.1 i}
  refine ⟨A,?_,fun i j x h k => dis _ i j _ h.1 k.1 h.2 k.2,
    fun i x hf => ⟨fun h => h.1,fun h => ⟨h,allD _ hf i _⟩⟩,?_,?_⟩
  · intro i
    have hc : (⋃ e ∈ L.onC i, (Sigma.mk e : G e → Sigma G) '' D e i).Countable :=
      (L.small i).biUnion (fun e _ => (sm e i).image _)
    apply hc.mono
    intro x h
    exact mem_iUnion₂.mpr ⟨x.1,h.1,x.2,h.2,rfl⟩
  · intro e he
    obtain ⟨k,hi,h⟩ := (rest e he).1
    exact ⟨k,hi,fun x i hx => h x i hx.2⟩
  · intro i b hb
    rcases L.up i b hb.2 hb.1 with ⟨e,he,hi,lt⟩ | h
    · have s := (rest e hi).2 i he b hb.1 hb.2 lt
      apply (s.image (f := Sigma.mk e) sigma_mk_injective.injOn).mono
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨⟨he,hx.1⟩,fun y => ?_⟩
      rw [T.upper lt,hx.2,one_mul]
    · let g (e : E) : Sigma G := ⟨e,1⟩
      have inj : Injective g := fun _ _ eq => congrArg Sigma.fst eq
      apply (h.image inj.injOn).mono
      rintro _ ⟨e,⟨he,hf,lt⟩,rfl⟩
      refine ⟨⟨he,allD _ hf _ _⟩,fun y => ?_⟩
      unfold g
      rw [T.upper lt,map_one,one_mul]

end CliffordCM
