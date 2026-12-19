import ProOneSat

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
theorem Witness.equal_direction (a : Witness F M s G r U l i j x y H)
    (b : Witness F M s G r U g i j w t H') : l = g := by
  let B := (U.erase i).erase j
  have n : x ∉ B := fun h =>
    (mem_tips.mp a.left).1 (mem_of_mem_erase (mem_of_mem_erase h))
  have p := a.through a.left Subset.rfl
  have q := b.through a.left Subset.rfl
  obtain ⟨P,hP,p⟩ := p
  obtain ⟨Q,hQ,q⟩ := q
  exact a.toScene.share a.active b.active hP hQ
    (by rw [card_insert_of_notMem n,card_complement_pair a.sizeU a.first a.last a.ne]) p q

omit [DecidableEq ι] in
theorem Witness.distinguish (a : Witness F M s G r U l i j x y H)
    (d : Distinct F s G r U) (b : Witness F M s G r U g v k w t H')
    (e : pegs G l = pegs G g) : l = g := by
  have q : x ∈ ({w,t} : Finset α) := by
    rw [←b.gate.points,←e];exact a.point a.left
  have f : y ∈ ({w,t} : Finset α) := by
    rw [←b.gate.points,←e];exact a.swap.point a.right
  rw [mem_insert,mem_singleton] at q f
  rcases q with rfl|rfl
  · have eq := f.resolve_left a.xy.symm
    subst t
    have := a.toNeed.distinct d a.first b.first a.left b.left
    have := a.toNeed.distinct d a.last b.last a.right b.right
    subst v k
    exact a.equal_direction b
  have eq := f.resolve_right a.xy.symm
  subst w
  have := a.toNeed.distinct d a.first b.last a.left b.right
  have := a.toNeed.distinct d a.last b.first a.right b.left
  subst v k
  exact a.equal_direction b.swap

omit [DecidableEq ι] in
theorem Witness.agree (a : Witness F M s G r U l i j x y H)
    (b : Witness F M s G r U l k v w t H') :
    ({i,j} : Finset α) = {k,v} := card_le_one.mp blockKeys_size _ a.key _ b.key

omit [DecidableEq ι] in
theorem Witness.transverse (a : Witness F M s G r U l i j x y H)
    (p : Witness F M s G r U g i k w t H')
    (q : Witness F M s G r U g j v x' y' T') : l = g := by
  have n : j ∈ ({i,k} : Finset α) := (p.agree q).symm ▸ (mem_insert_self j {v})
  have h := mem_singleton.mp ((mem_insert.mp n).resolve_left a.ne.symm)
  subst k
  exact a.equal_direction p

end Sauer.Products.Main
