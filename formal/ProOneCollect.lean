import ProOneInvoice

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

omit [DecidableEq ι] in
theorem collect (J : Finset ι) (P : ι → Family α → Prop)
    (ex : ∀ l ∈ J, ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 ∧ P l C) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 * J.card ∧
      ∀ l ∈ J, ∃ X ⊆ C, P l X := by
  classical
  have v (l) : ∃ C : Family α, l ∈ J → Uniform 3 C ∧ C.card ≤ 3 ∧ P l C := by
    by_cases q : l ∈ J
    · obtain ⟨C,c⟩ := ex l q
      exact ⟨C,fun _ => c⟩
    exact ⟨∅,fun z => (q z).elim⟩
  choose L g using v
  refine ⟨J.biUnion L,?_,?_,?_⟩
  · intro T j
    obtain ⟨l,u,z⟩ := mem_biUnion.mp j
    exact (g l u).1 T z
  · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 3)
      fun l u => (g l u).2.1).trans ?_)
    simp [Nat.mul_comm]
  intro l p
  exact ⟨L l,fun _ h => mem_biUnion.mpr ⟨l,p,h⟩,(g l p).2.2⟩

theorem Scene.charge_all {f : ↥D → ι} (d : Scene F M s G)
    (a : ∀ i, Ask F M s G i.val (f i)) (inj : Function.Injective f)
    (groups : ∀ l ∈ J, l ∈ s ∧ (G l).card = 2) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 * J.card ∧
      ∀ l ∈ J, Honour G C l ∧ ∀ r, Due F M s G D f r l → Credit G C l r := by
  obtain ⟨C,u,c,z⟩ := collect J
    (fun l C => Honour G C l ∧ ∀ r, Due F M s G D f r l → Credit G C l r)
    (fun l h => d.charge a inj (groups l h).1 (groups l h).2)
  refine ⟨C,u,c,?_⟩
  intro l h
  obtain ⟨Y,y,v,w⟩ := z l h
  exact ⟨v.mono y, fun r p => (w r p).mono y⟩

end Sauer.Products.Main
