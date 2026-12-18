import ProductWitness

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α : Type*} [DecidableEq α]
variable {F M X Y C : Family α} {U V T P Q : Finset α}

variable {x y i j w t : α} {H B : Finset α}

def swapOne (U : Finset α) (i w : α) := insert w (U.erase i)

lemma swap_size (u : U.card = 4) (hi : i ∈ U) (w0 : w ∉ U) :
    (swapOne U i w).card = 4 := by
  rw [swapOne,card_insert_of_notMem (fun z => w0 (mem_of_mem_erase z)),card_erase_of_mem hi,u]

lemma swap_hit (u : U.card = 4) (hi : i ∈ U) (w0 : w ∉ U) :
    Touch U (swapOne U i w) :=
  touching_face (C := U.erase i) (u.trans (swap_size u hi w0).symm)
    (by rw [card_erase_of_mem hi,u])
    (erase_subset ..) (subset_insert ..)

lemma swap_avoid (hj : j ∈ U) (ne : i ≠ j) (w0 : w ∉ U) (t0 : t ∉ U)
    (wt : w ≠ t) : ¬ Touch (swapOne U i w) (swapOne U j t) := by
  intro o
  have jw : j ≠ w := fun e => w0 (e ▸ hj)
  have jt : j ≠ t := fun e => t0 (e ▸ hj)
  have z : w ∈ swapOne U i w := mem_insert_self ..
  have r : w ∉ swapOne U j t :=
    fun m => (mem_insert.mp m).elim wt (fun s => w0 (mem_of_mem_erase s))
  have a : j ∈ swapOne U i w := mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩)
  have b := o.keep z r a jw
  exact (mem_insert.mp b).elim jt (notMem_erase _ _)

lemma omit_in (u : U.card = 4) (p : P.card = 4) (hi : i ∈ U) (w0 : w ∉ U)
    (away : ¬ Touch U P) (o : Touch (swapOne U i w) P) :
    (P ∩ U).card = 2 ∧ w ∈ P ∧ i ∉ P := by
  have n : (P ∩ U).card ≤ 2 := by
    by_contra! h
    obtain ⟨B,hb,b⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ (P ∩ U).card by omega)
    exact away (touching_face (u.trans p.symm) (show B.card + 1 = U.card by omega)
      (hb.trans inter_subset_right) (hb.trans inter_subset_left))
  let C := (swapOne U i w) ∩ P
  have c : 3 ≤ C.card := by
    have := card_sdiff_add_card_inter (swapOne U i w) P
    have e := swap_size u hi w0
    have a := o.1
    unfold C
    omega
  have c₀ : C.erase w ⊆ P ∩ U := by
    intro z hz
    obtain ⟨h,m⟩ := mem_erase.mp hz
    obtain ⟨k,g⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨g,mem_of_mem_erase ((mem_insert.mp k).resolve_left h)⟩
  have h := card_le_card c₀
  have w' : w ∈ C := by
    by_contra hw
    rw [erase_eq_of_notMem hw] at h
    omega
  have wc : w ∈ P := (mem_inter.mp w').2
  rw [card_erase_of_mem w'] at h
  refine ⟨by omega,wc,?_⟩
  intro mi
  have ei : i ∈ C.erase w :=
    (eq_of_subset_of_card_le c₀ (by rw [card_erase_of_mem w'];omega)).symm ▸
      (show i ∈ P ∩ U from mem_inter.mpr ⟨mi,hi⟩)
  obtain ⟨d,k⟩ := mem_erase.mp ei
  exact notMem_erase i U ((mem_insert.mp (mem_inter.mp k).1).resolve_left d)

lemma apex_required (h : H.card = 3) (x0 : x ∉ H) (y0 : y ∉ H) (t4 : T.card = 4)
    (yes : Touch T (insert x H)) (no : ¬ Touch T (insert y H)) :
    x ∈ T := by
  by_contra a
  exact no (touching_face (C := H) (by rw [card_insert_of_notMem y0,h,t4])
    (by omega) (by simpa [erase_eq_of_notMem x0] using yes.symm.side (mem_insert_self ..) a) (subset_insert ..))

lemma side_tip (h : H.card = 3) (x0 : x ∉ H) (y0 : y ∉ H)
    (u : U.card = 4) (hi : i ∈ U) (hj : j ∈ U) (w0 : w ∉ U) (t0 : t ∉ U)
    (yes : Touch (swapOne U i w) (insert x H))
    (no : ¬ Touch (swapOne U i w) (insert y H))
    (other : Touch (swapOne U j t) (insert y H))
    (miss : ¬ Touch (swapOne U j t) (insert x H)) :
    x = w ∨ x = j := by
  have hx := apex_required h x0 y0 (swap_size u hi w0) yes no
  rcases mem_insert.mp hx with e | e
  · exact Or.inl e
  right
  by_contra bad
  have f : x ∈ swapOne U j t := mem_insert_of_mem (mem_erase.mpr ⟨bad,mem_of_mem_erase e⟩)
  apply miss
  have g : insert x H \ (swapOne U j t) ⊆ insert y H \ (swapOne U j t) := by
    intro z hz
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_insert_of_mem ((mem_insert.mp m).resolve_left (fun e => n (e.symm ▸ f))),n⟩
  have b := (card_le_card g).trans other.2
  exact ⟨(card_sdiff_comm (show (swapOne U j t).card = (insert x H).card by
    rw [swap_size u hj t0,card_insert_of_notMem x0,h])).le.trans b,b⟩

end Sauer.Products
