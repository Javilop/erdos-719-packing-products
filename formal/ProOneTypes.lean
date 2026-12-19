import ProOneClass

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

theorem Need.another (a : Need F M s G r U) (iU : i ∈ U)
    (x0 : x ∈ tips F s G r U i) (y0 : y ∈ tips F s G r U i) (n : x ≠ y) :
    ∃ j ∈ U, i ≠ j ∧ x ∈ tips F s G r U j ∧ y ∈ tips F s G r U j := by
  by_contra! h
  have t (j) (l : j ∈ U) (d : i ≠ j) :
      tips F s G r U j = {x} ∨ tips F s G r U j = {y} :=
    a.small l (a.only_two_elsewhere iU x0 y0 n l d) (fun u => h _ l d u.1 u.2)
  obtain ⟨j,l,jj⟩ : ∃ j ∈ U, i ≠ j := by
    by_contra! u
    have := card_le_card (show U ⊆ {i} from fun _ z => mem_singleton.mpr (u _ z).symm)
    rw [a.sizeU,card_singleton] at this
    omega
  obtain ⟨b,bU,c,cU,bi,bj,ci,cj,bc⟩ := enough a.sizeU iU l jj
  have p := t _ l jj
  have q := t _ bU bi.symm
  have v := t _ cU ci.symm
  have g := a.diff b bU j l bj
  have f := a.diff c cU j l cj
  have w := a.diff b bU c cU bc
  grind

theorem Need.classify (a : Need F M s G r U) :
    Distinct F s G r U ∨ ∃ x y, Repeated F s G r U x y := by
  by_cases z : Distinct F s G r U
  · exact .inl z
  unfold Distinct at z
  push Not at z
  obtain ⟨i,u,v⟩ := z
  obtain ⟨x,h⟩ := a.full _ u
  obtain ⟨y,k,n⟩ : ∃ y ∈ tips F s G r U i, x ≠ y := by
    by_contra! t
    exact v _ (Subset.antisymm (fun _ q => mem_singleton.mpr (t _ q).symm)
      (singleton_subset_iff.mpr h))
  obtain ⟨j,l,m,g,w⟩ := a.another u h k n
  refine .inr ⟨x,y,n,?_⟩
  intro t r
  by_cases e : i = t
  · subst t
    exact a.only_two_elsewhere l g w n u m.symm
  exact a.only_two_elsewhere u h k n r e

omit [DecidableEq ι] in
theorem Distinct.unique (p : Distinct F s G r U) (iU : i ∈ U)
    (x0 : x ∈ tips F s G r U i) (y0 : y ∈ tips F s G r U i) : x = y := by
  obtain ⟨w,h⟩ := p _ iU
  rw [h] at x0 y0
  exact (mem_singleton.mp x0).trans (mem_singleton.mp y0).symm

end Sauer.Products.Main
