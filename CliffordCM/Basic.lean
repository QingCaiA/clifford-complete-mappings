import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Equiv.Basic

namespace CliffordCM
open Function Set
universe u
variable {E : Type u} [PartialOrder E] {G : E → Type u} [∀ e, Group (G e)]

def HasCM {S : Type u} (op : S → S → S) : Prop :=
  ∃ f : S → S, Bijective f ∧ Bijective (fun x => op x (f x))

/-- Only the displayed laws of a semilattice of groups are needed. -/
structure Table (G : E → Type u) [∀ e, Group (G e)] where
  mul : Sigma G → Sigma G → Sigma G
  left : ∀ x y, (mul x y).1 ≤ x.1
  right : ∀ x y, (mul x y).1 ≤ y.1
  same : ∀ e (x y : G e), mul ⟨e,x⟩ ⟨e,y⟩ = ⟨e,x*y⟩
  proj : ∀ {a b : E}, b < a → G a →* G b
  upper : ∀ {a b : E} (h : b < a) (x : G a) (y : G b),
    mul ⟨a,x⟩ ⟨b,y⟩ = ⟨b,proj h x * y⟩

def Bad (G : E → Type u) [∀ e, Group (G e)] (e : E) : Prop :=
  Finite (G e) ∧ ¬ HasCM (fun x y : G e => x * y)

structure Point (G : E → Type u) [∀ e, Group (G e)] where
  e : E
  a : G e
  z : ℤ
  ok : Finite (G e) → a = 1 ∧ z = 0

noncomputable def base (G : E → Type u) [∀ e, Group (G e)] (e : E) : Point G :=
  ⟨e,1,0,fun _ => ⟨rfl,rfl⟩⟩

def Rise (x y : Point G) : Prop :=
  x.e < y.e ∨ (Sigma.mk x.e x.a : Sigma G) = ⟨y.e,y.a⟩ ∧ x.z < y.z

def Cover (G : E → Type u) [∀ e, Group (G e)] : Prop :=
  ∃ (ι : Type u) (c : ι × ℤ → Point G), Injective c ∧
    (∀ i n, Rise (c (i,n)) (c (i,n+1))) ∧ ∀ e, Bad G e → base G e ∈ range c

omit [PartialOrder E] in
theorem finite_point (x : Point G) (h : Finite (G x.e)) : x = base G x.e := by
  obtain ⟨e,a,z,ok⟩ := x
  obtain ⟨rfl,rfl⟩ := ok h
  rfl

theorem rise_le {x y : Point G} (h : Rise x y) : x.e ≤ y.e :=
  h.elim le_of_lt (fun k => le_of_eq (congrArg Sigma.fst k.1))

theorem rise_irr (x : Point G) : ¬ Rise x x :=
  fun h => h.elim (lt_irrefl _) (fun k => lt_irrefl _ k.2)

theorem rise_trans {x y z : Point G} (h : Rise x y) (k : Rise y z) : Rise x z := by
  rcases h with a|a
  · exact .inl (lt_of_lt_of_le a (rise_le k))
  rcases k with b|b
  · exact .inl (lt_of_eq_of_lt (congrArg Sigma.fst a.1) b)
  exact .inr ⟨a.1.trans b.1, lt_trans a.2 b.2⟩

end CliffordCM
