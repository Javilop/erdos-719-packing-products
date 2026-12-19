import ProOneSpread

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
theorem Need.can (a : Need F M s G r U) (x : ∀ j ∈ U, i ≠ j → tips F s G r U j ≠ {w})
    (j : α) (m : j ∈ U) (n : i ≠ j) : ∃ t ∈ tips F s G r U j, w ≠ t := by
  by_contra! h
  obtain ⟨t,z⟩ := a.full _ m
  exact x _ m n (Subset.antisymm (fun _ q => mem_singleton.mpr (h _ q).symm)
    (singleton_subset_iff.mpr ((h _ z).symm ▸ z)))

theorem Need.only_two_elsewhere (a : Need F M s G r U) (iU : i ∈ U)
    (x0 : x ∈ tips F s G r U i) (y0 : y ∈ tips F s G r U i) (n : x ≠ y)
    (jU : j ∈ U) (m : i ≠ j) : tips F s G r U j ⊆ {x,y} := by
  intro z h
  rw [mem_insert,mem_singleton]
  by_contra! g
  have v (k : α) (w : k ∈ U) (_ : j ≠ k) : tips F s G r U k ≠ {z} := by
    intro q
    have rz : z ∈ tips F s G r U k := by rw [q];simp
    by_cases l : k = i
    · subst k
      exact g.1 (mem_singleton.mp (q ▸ x0 : x ∈ ({z} : Finset α))).symm
    have f (b) (j : b ∈ U) (v : k ≠ b) : tips F s G r U b ≠ {z} :=
      a.diff k w b j v z q
    exact n (a.spread w rz (a.can f) iU l x0 y0 g.1 g.2)
  exact n (a.spread jU h (a.can v) iU m.symm x0 y0 g.1 g.2)

omit [DecidableEq ι] in
theorem Need.small (a : Need F M s G r U) (iU : i ∈ U)
    (z : tips F s G r U i ⊆ {x,y})
    (q : ¬(x ∈ tips F s G r U i ∧ y ∈ tips F s G r U i)) :
    tips F s G r U i = {x} ∨ tips F s G r U i = {y} := by
  obtain ⟨w,h⟩ := a.full _ iU
  have l (t) (f : t ∈ tips F s G r U i) : t = x ∨ t = y := by
    simpa only [mem_insert,mem_singleton] using z f
  rcases l _ h with rfl|rfl
  · left
    exact Subset.antisymm (fun _ c => mem_singleton.mpr
      ((l _ c).resolve_right (fun k => q ⟨h,k ▸ c⟩))) (singleton_subset_iff.mpr h)
  right
  exact Subset.antisymm (fun _ c => mem_singleton.mpr
    ((l _ c).resolve_left (fun k => q ⟨k ▸ c,h⟩))) (singleton_subset_iff.mpr h)

end Sauer.Products.Main
