import ProOneRelay

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

theorem Crooked.next (a : Crooked F M s G r U l i j h) (ku : k ∈ U)
    (ki : k ≠ i) (kj : k ≠ j) (kh : k ≠ h) : ∃ g, Crooked F M s G r U g i k j := by
  obtain ⟨hu,hi,hj⟩ := a.center_in
  rcases a.toNeed.shape a.first ku ki.symm with ⟨g,x,y,H,b⟩|⟨g,w,b⟩
  · have h0 := (mem_tips.mp b.left).1
    have e : ({h,j,x} : Finset α).card = 3 :=
      card_eq_three.mpr ⟨h,j,x,hj,fun v => h0 (v ▸ hu),fun v => h0 (v ▸ a.last),rfl⟩
    have y : ({h,j} : Finset α) ⊆ (U.erase i).erase k :=
      insert_subset (mem_erase.mpr ⟨kh.symm,mem_erase.mpr ⟨hi,hu⟩⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr
          ⟨kj.symm,mem_erase.mpr ⟨a.ne.symm,a.last⟩⟩))
    exact (a.toScene.forbid a.active b.active a.key b.key a.ne.symm kj.symm e
      (a.spoke _ (mem_union_left _ b.left) _ (mem_insert_of_mem (mem_singleton_self j)))
      (b.through b.left y) (by intro t v;simp only [mem_insert,mem_singleton] at v ⊢;grind)).elim
  have v : w ≠ h := fun e => a.rare (e ▸ b) kj.symm
  have y : ((U.erase i).erase k).card = 2 := card_complement_pair a.sizeU a.first ku ki.symm
  have z : (U.erase i).erase k = {h,j} :=
    (eq_of_subset_of_card_le
      (insert_subset (mem_erase.mpr ⟨kh.symm,mem_erase.mpr ⟨hi,hu⟩⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨kj.symm,mem_erase.mpr ⟨a.ne.symm,a.last⟩⟩)))
      (by rw [y,card_pair hj])).symm
  have c := b.center
  rw [z,mem_insert,mem_singleton] at c
  exact ⟨g,(c.resolve_left v) ▸ b⟩

/-- A form B at ij forces two distinct witnesses through h to have
    the same centre k. Five pairs of directions already give the contradiction. -/
theorem Crooked.false (a : Crooked F M s G r U l i j h) : False := by
  have c := card_complement_pair a.sizeU a.first a.last a.ne
  obtain ⟨k,y,t⟩ : ∃ k ∈ (U.erase i).erase j, k ≠ h := by
    by_contra! p
    have z := card_le_card (show (U.erase i).erase j ⊆ {h} from
      fun _ u => mem_singleton.mpr (p _ u))
    rw [c,card_singleton] at z
    omega
  obtain ⟨kj,u⟩ := mem_erase.mp y
  obtain ⟨ki,ku⟩ := mem_erase.mp u
  obtain ⟨hu,hi,hj⟩ := a.center_in
  obtain ⟨_,b⟩ := a.next ku ki kj t
  obtain ⟨_,c⟩ := b.next hu hi t.symm hj
  obtain ⟨_,m⟩ := a.flip.next ku kj ki t
  obtain ⟨_,n⟩ := m.next hu hj t.symm hi
  exact c.flip.rare n.flip a.ne

theorem Need.watch (a : Need F M s G r U) (l : i ∈ U) (m : j ∈ U) (n : i ≠ j) :
    ∃ g x y H, Witness F M s G r U g i j x y H := by
  rcases a.shape l m n with q|⟨_,_,q⟩
  · exact q
  exact q.false.elim

end Sauer.Products.Main
