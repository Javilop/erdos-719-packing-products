import ProOneActive

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

/-- Once a local member touches a paired group, that group is among
    the witnesses through its direction and its end has the local tip. -/
theorem Need.saturated (a : Need F M s G r U) (iu : i ∈ U) (u : w ∈ tips F s G r U i)
    (j : g ∈ s) (n : g ≠ r) (p : P ∈ G g) (k : Touch (swapOne U i w) P) :
    ∃ b x y H, Witness F M s G r U g i b x y H ∧ P = insert w H := by
  have v := a.size4 P (a.valid _ j p)
  have f := (mem_tips.mp u).1
  obtain ⟨z,t,h⟩ := omit_in a.sizeU v iu f (a.separate _ a.index _ j n.symm _ a.atG _ p) k
  obtain ⟨b,e,m⟩ : ∃ b ∈ U.erase i, b ∉ P := by
    by_contra! h
    have := card_le_card (show U.erase i ⊆ P ∩ U from fun _ w =>
      mem_inter.mpr ⟨h _ w,mem_of_mem_erase w⟩)
    rw [card_erase_of_mem iu,a.sizeU,z] at this
    omega
  obtain ⟨bi,bu⟩ := mem_erase.mp e
  obtain ⟨l,x,y,H,q⟩ := a.watch iu bu bi.symm
  have b : P ∩ U ⊆ H := by
    apply subset_trans _ (show H ∩ U ⊆ H from inter_subset_left)
    rw [q.footprint]
    intro a j
    obtain ⟨r,s⟩ := mem_inter.mp j
    exact mem_erase.mpr ⟨fun h => m (h ▸ r),mem_erase.mpr ⟨fun z => h (z ▸ r),s⟩⟩
  have x := a.toScene.share j q.active p (q.option u)
    (show (insert w (P ∩ U)).card = 3 from by
      rw [card_insert_of_notMem (fun y => f (mem_inter.mp y).2),z])
    (insert_subset t inter_subset_left) (insert_subset_insert w b)
  subst g
  exact ⟨_,_,_,_,q,q.spot u p t⟩

omit [DecidableEq ι] in
theorem Need.distinct (a : Need F M s G r U) (h : Distinct F s G r U)
    (u : i ∈ U) (v : j ∈ U) (a₀ : w ∈ tips F s G r U i)
    (b₀ : w ∈ tips F s G r U j) : i = j := by
  obtain ⟨x,l⟩ := h _ u
  obtain ⟨y,m⟩ := h _ v
  rw [l] at a₀
  rw [m] at b₀
  have z := (mem_singleton.mp a₀).symm.trans (mem_singleton.mp b₀)
  subst y
  by_contra n
  exact a.diff _ u _ v n _ l m

omit [DecidableEq ι] in
theorem Witness.all_pegs (a : Witness F M s G r U l i j x y H)
    (q : Repeated F s G r U w t) : pegs G l = {w,t} := by
  rw [a.gate.points]
  exact eq_of_subset_of_card_le
    (insert_subset (q.2 _ a.first a.left) (singleton_subset_iff.mpr (q.2 _ a.last a.right)))
    (by rw [card_pair q.1,card_pair a.xy])

end Sauer.Products.Main
