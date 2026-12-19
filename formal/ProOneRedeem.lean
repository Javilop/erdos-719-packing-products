import ProOneSingle
import ProOneMaster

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
theorem Witness.redeem (a : Witness F M s G r U l i j x y H)
    (e : insert x (tag G l U) ∈ C) : Clean F s G r U C := by
  let A := insert y (tag G l U)
  have out : y ∉ tag G l U := by
    rw [tag,a.gate.core]
    exact fun h => a.yout (mem_inter.mp h).1
  have z : A.card = 3 := by unfold A;rw [card_insert_of_notMem out,a.tag_two]
  have ok : ∀ w ∈ tips F s G r U i ∪ tips F s G r U j,
      insert w ((U.erase i).erase j) ∈ insert A C := by
    intro w h
    rw [← a.core]
    rcases a.values w h with rfl|rfl
    · exact mem_insert_of_mem e
    exact mem_insert_self ..
  exact a.toSole.finish a.first a.last a.ne z
    (fun w h => (pay_same_tip _ (ok w (mem_union_left _ h))).1)
    (fun w h => (pay_same_tip _ (ok w (mem_union_right _ h))).2)

omit [DecidableEq ι] in
theorem Assisted.clean (a : Assisted F M s G C r) : Clean F s G r (row G r) C := by
  obtain ⟨l,⟨i,j,x,y,H,p⟩,w,v,z⟩ := a
  rw [p.gate.points,mem_insert,mem_singleton] at v
  rcases v with rfl|rfl
  · exact p.redeem z
  exact p.swap.redeem z

omit [DecidableEq ι] in
theorem Sole.clean (a : Sole F M s G r U)
    (give : Need F M s G r (row G r) → Assisted F M s G C r) :
    Clean F s G r U C := by
  by_cases f : ∀ i ∈ U, (tips F s G r U i).Nonempty
  · by_cases d : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ w,
        tips F s G r U i = {w} → tips F s G r U j ≠ {w}
    · rw [← a.ident]
      exact (give (by rw [a.ident];exact ⟨a,f,d⟩)).clean
    push Not at d
    obtain ⟨i,hi,j,hj,n,w,l,k⟩ := d
    exact a.coincide hi hj n l k
  push Not at f
  obtain ⟨i,u,v⟩ := f
  exact a.missing u (not_nonempty_iff_eq_empty.mpr v)

end Sauer.Products.Main
