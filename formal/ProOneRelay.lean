import ProOneShape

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
theorem Crooked.flip (a : Crooked F M s G r U l i j h) : Crooked F M s G r U l j i h :=
  ⟨a.toNeed,a.active,a.last,a.first,a.ne.symm,by rw [pair_comm];exact a.key,
    by rw [erase_right_comm];exact a.center,by rw [pair_comm,union_comm];exact a.spoke⟩

omit [DecidableEq ι] in
theorem Witness.through (a : Witness F M s G r U l i j x y H)
    (u : w ∈ tips F s G r U i) (q : B ⊆ (U.erase i).erase j) :
    Contains G l (insert w B) := by
  have t : insert w H ∈ G l := by
    rw [a.ends]
    exact mem_insert.mpr ((a.values _ (mem_union_left _ u)).imp (fun h => by rw [h])
      (fun h => mem_singleton.mpr (by rw [h])))
  exact ⟨_,t,insert_subset_insert w (q.trans (a.footprint ▸ inter_subset_left))⟩

omit [DecidableEq ι] in
theorem Scene.forbid (a : Scene F M s G) (v : l ∈ s) (w : g ∈ s)
    (las : ({i,j} : Finset α) ∈ blockKeys U (G l))
    (now : ({i,k} : Finset α) ∈ blockKeys U (G g)) (ji : j ≠ i) (jk : j ≠ k)
    (q : E.card = 3) (f : Contains G l E) (t : Contains G g B) (e : E ⊆ B) : False := by
  obtain ⟨P,p,c⟩ := f
  obtain ⟨Q,d,b⟩ := t
  have y := a.share v w p d q c (e.trans b)
  subst g
  have m := card_le_one.mp blockKeys_size _ las _ now
  have x : j ∈ ({i,k} : Finset α) := m ▸ (by simp : j ∈ ({i,j} : Finset α))
  exact jk (mem_singleton.mp ((mem_insert.mp x).resolve_left ji))

omit [DecidableEq ι] in
theorem Crooked.center_in (a : Crooked F M s G r U l i j h) :
    h ∈ U ∧ h ≠ i ∧ h ≠ j := by
  obtain ⟨v,q⟩ := mem_erase.mp a.center
  obtain ⟨w,t⟩ := mem_erase.mp q
  exact ⟨t,w,v⟩

omit [DecidableEq ι] in
theorem Crooked.rare (a : Crooked F M s G r U l i j h) (b : Crooked F M s G r U g i k h)
    (d : j ≠ k) : False := by
  obtain ⟨w,u⟩ := a.full _ a.first
  have n := (mem_tips.mp u).1
  have f := a.center_in
  have e : ({h,i,w} : Finset α).card = 3 :=
    card_eq_three.mpr ⟨h,i,w,f.2.1,fun v => n (v ▸ f.1),fun v => n (v ▸ a.first),rfl⟩
  exact a.toScene.forbid a.active b.active a.key b.key a.ne.symm d e
    (a.spoke _ (mem_union_left _ u) _ (mem_insert_self _ _))
    (b.spoke _ (mem_union_left _ u) _ (mem_insert_self _ _)) Subset.rfl

end Sauer.Products.Main
