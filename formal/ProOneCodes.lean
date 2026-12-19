import ProOneBags
import ProOneColour

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

def codes (G : ι → Family α) (Z : Finset ι) : Finset (Finset α × Finset α) :=
  Z.biUnion (fun l => (powersetCard 2 (plate G l)).image (fun B => (B,pegs G l)))

theorem Bags.codes_card (d : Bags F M s G R Z) : (codes G Z).card ≤ Z.card * 3 := by
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 3)
    (fun l z => card_image_le.trans ?_)).trans (by simp))
  rw [card_powersetCard,(d.has z).2.2.1]
  decide

theorem Bags.codes_shape (d : Bags F M s G R Z) {e : Finset α × Finset α}
    (m : e ∈ codes G Z) :
    e.1.card = 2 ∧ ∃ x ∈ e.2, x ∉ e.1 := by
  obtain ⟨l,z,h⟩ := mem_biUnion.mp m
  obtain ⟨B,k,rfl⟩ := mem_image.mp h
  obtain ⟨i,u⟩ := card_pos.mp (show 0 < (pegs G l).card by rw [(d.has z).2.2.2];decide)
  obtain ⟨sub,n⟩ := mem_powersetCard.mp k
  exact ⟨n,i,u,fun v => pegs_away u (sub v)⟩

theorem Bags.monochrome (d : Bags F M s G R Z) (f : α → Fin 3)
    (u : r ∈ R) : ∃ l, Ask F M s G r l ∧
    (label G l r,pegs G l) ∈ sameColour (codes G Z) Prod.fst f := by
  obtain ⟨B,h,m⟩ := monochromatic_pair f (d.need r u).sizeU
  obtain ⟨l,a,t⟩ := (d.need r u).for_pair h
  refine ⟨l,a,mem_same.mpr ⟨?_,?_⟩⟩
  · exact mem_biUnion.mpr ⟨l,d.out u a,mem_image.mpr
      ⟨label G l r,mem_powersetCard.mpr ⟨inter_subset_left,a.size⟩,rfl⟩⟩
  · rw [t]
    exact m

theorem Bags.one_per_pair (d : Bags F M s G R Z) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ Z.card ∧
      ∀ r ∈ R, Assisted F M s G C r := by
  obtain ⟨f,w⟩ := cheap_colour (codes G Z) Prod.fst (fun _ z => (d.codes_shape z).1)
  let A := sameColour (codes G Z) Prod.fst f
  have cheap : A.card ≤ Z.card := by
    change 3 * A.card ≤ _ at w
    have := d.codes_card
    omega
  have ex (e : ↥A) := (d.codes_shape (mem_same.mp e.property).1).2
  choose x u v using ex
  let pay (e : ↥A) := insert (x e) e.val.1
  let C := univ.image pay
  refine ⟨C,?_,?_,?_⟩
  · intro T h
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    unfold pay
    rw [card_insert_of_notMem (v e),(d.codes_shape (mem_same.mp e.property).1).1]
  · have a : C.card ≤ (univ (α := ↥A)).card := card_image_le
    rw [card_univ,Fintype.card_coe] at a
    exact a.trans cheap
  · intro r j
    obtain ⟨l,p,h⟩ := d.monochrome f j
    let e : ↥A := ⟨_,h⟩
    exact ⟨l,p,x e,u e,mem_image.mpr ⟨e,mem_univ _,rfl⟩⟩

end Sauer.Products.Main
