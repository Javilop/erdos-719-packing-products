import ProOnePack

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
theorem Witness.shared (a : Witness F M s G r U l i j x y H)
    (b : Witness F M s G m V l v k w t H) :
    ∃ h ∈ tag G l U, h ∈ tag G l V := by
  by_contra! h
  have v : Disjoint (tag G l U) (tag G l V) := disjoint_left.mpr fun _ x => h _ x
  have z := card_le_card (show tag G l U ∪ tag G l V ⊆ plate G l from
    union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint v,a.tag_two,b.tag_two,a.gate.core,a.triple] at z
  omega

omit [DecidableEq ι] in
theorem Witness.tip_neq (a : Witness F M s G r U l i j x y H) :
    x ≠ i := fun v => (mem_tips.mp a.left).1 (v.symm ▸ a.first)

omit [DecidableEq ι] in
theorem Witness.aligned (a : Witness F M s G r U l i j x y H)
    (b : Witness F M s G m V l v k w t H)
    (n : tag G l U ≠ tag G l V)
    (p : Touch (swapOne U i x) (swapOne V v w)) : j = k ∧ x = w := by
  obtain ⟨z,u,h⟩ := Finset.not_subset.mp (show ¬tag G l U ⊆ tag G l V from
    fun t => n (eq_of_subset_of_card_le t (by rw [a.tag_two,b.tag_two])))
  have zo : z ∉ V := fun t => h (mem_inter.mpr ⟨(mem_inter.mp u).1,t⟩)
  have zh : z ∈ H := a.gate.core ▸ (mem_inter.mp u).1
  have xf := disjoint_left.mp b.points_away (a.point a.left)
  have jh := a.swap.outside
  have f : z ∈ swapOne U i x := by rw [a.rest a.left];simp [u]
  have g : z ∉ swapOne V v w := fun t =>
    (mem_insert.mp t).elim (fun k => b.xout (k ▸ zh)) (fun k => zo (mem_of_mem_erase k))
  have s := p.keep f g (mem_insert_self _ _)
    (show x ≠ z from fun t => a.xout (t.symm ▸ zh))
  have q := p.keep f g
    (show j ∈ swapOne U i x from mem_insert_of_mem (mem_erase.mpr ⟨a.ne.symm,a.last⟩))
    (show j ≠ z from fun t => jh (t.symm ▸ zh))
  have xw : x = w := (mem_insert.mp s).resolve_right (fun k => xf (mem_of_mem_erase k))
  have nj : j ≠ w := fun t => (mem_tips.mp a.left).1 ((t.trans xw.symm) ▸ a.last)
  rw [b.rest b.left] at q
  exact ⟨(mem_insert.mp ((mem_insert.mp q).resolve_left nj)).resolve_right
    (fun z => jh (b.gate.core ▸ (mem_inter.mp z).1)),xw⟩

omit [DecidableEq ι] in
theorem Witness.next_tag (a : Witness F M s G r U l i j x y H) (u : h ∈ tag G l U) :
    ∃ z ∈ U, i ≠ z ∧ z ≠ j ∧ z ≠ h := by
  have : ((tag G l U).erase h).card = 1 := by rw [card_erase_of_mem u,a.tag_two]
  obtain ⟨z,v⟩ := card_pos.mp (by omega : 0 < ((tag G l U).erase h).card)
  obtain ⟨f,w⟩ := mem_erase.mp v
  rw [a.core] at w
  obtain ⟨n,t⟩ := mem_erase.mp w
  obtain ⟨m,o⟩ := mem_erase.mp t
  exact ⟨z,o,m.symm,n,f⟩

end Sauer.Products.Main
