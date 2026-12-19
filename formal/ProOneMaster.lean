import ProOnePlan

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

def pairs (s : Finset ι) (G : ι → Family α) := s.filter (fun l => (G l).card = 2)

theorem Bags.billing (p : Bags F M s G R Z) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 * Z.card ∧
      (∀ l ∈ Z, Honour G C l) ∧ ∀ r ∈ R, Assisted F M s G C r := by
  obtain ⟨A,u,c,h⟩ := p.general
  obtain ⟨B,v,q,e⟩ := p.one_per_pair
  refine ⟨A ∪ B,union_uniform u v,?_,fun l j => (h l j).mono subset_union_left,
    fun r k => (e r k).mono subset_union_right⟩
  have := card_union_le A B
  omega

theorem Scene.charge_pairs (d : Scene F M s G) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 * (pairs s G).card ∧
      (∀ l ∈ pairs s G, Honour G C l) ∧
      ∀ r, Need F M s G r (row G r) → Assisted F M s G C r := by
  obtain ⟨D,R,Z,f,p⟩ := planning F M s G
  let J := pairs s G \ Z
  have sub : Z ⊆ pairs s G := by
    intro l z
    obtain ⟨k,g,_⟩ := p.zones.has z
    exact mem_filter.mpr ⟨k,g⟩
  obtain ⟨A,u,c,h,e⟩ := p.zones.billing
  obtain ⟨B,v,q,j⟩ := d.charge_all p.assigned p.inj
    (J := J) (fun _ k => mem_filter.mp (mem_sdiff.mp k).1)
  refine ⟨A ∪ B,union_uniform u v,?_,?_,?_⟩
  · have := card_union_le A B
    have g : J.card + Z.card = (pairs s G).card := card_sdiff_add_card_eq_card sub
    omega
  · intro l k
    by_cases z : l ∈ Z
    · exact (h l z).mono subset_union_left
    exact (j l (mem_sdiff.mpr ⟨k,z⟩)).1.mono subset_union_right
  intro r a
  rcases p.claim a with b|⟨l,w⟩
  · exact (e r b).mono subset_union_left
  have m := w.ask p.assigned
  have z : l ∈ J := mem_sdiff.mpr ⟨mem_filter.mpr m.at_pair,p.other w⟩
  exact ⟨l,m,((j l z).2 r w).mono subset_union_right⟩

end Sauer.Products.Main
