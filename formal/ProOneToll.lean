import ProOneBags

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

theorem Bags.above (d : Bags F M s G R Z) (u : r ∈ R) (a : Ask F M s G r l)
    (h : i ∈ label G l r) (J : Finset ι)
    (full : ∀ g ∈ Z, insert i (pegs G l) ∈ trades G g → g ∈ J) : 3 ≤ J.card := by
  let V := (row G r).erase i
  have iv : i ∈ row G r := (mem_inter.mp h).2
  have size : V.card = 3 := by
    unfold V
    rw [card_erase_of_mem iv,a.need.sizeU]
  let p (x : α) : Finset α := {i,x}
  have sub : V.image p ⊆ J.image (fun g => label G g r) := by
    intro B k
    obtain ⟨j,e,rfl⟩ := mem_image.mp k
    obtain ⟨ne,jv⟩ := mem_erase.mp e
    have q : p j ∈ powersetCard 2 (row G r) :=
      mem_powersetCard.mpr ⟨insert_subset iv (singleton_subset_iff.mpr jv),card_pair ne.symm⟩
    obtain ⟨g,b,f⟩ := a.need.for_pair q
    have ip : i ∈ label G g r := by rw [f];exact mem_insert_self ..
    refine mem_image.mpr ⟨g,full g (d.out u b) ?_,f⟩
    rw [a.pegs_same b (d.repeats r u)]
    exact mem_image.mpr ⟨i,(mem_inter.mp ip).1,rfl⟩
  have inj : Set.InjOn p V := by
    intro x h y _ z
    have e : x ∈ p y := by rw [← z];simp [p]
    exact mem_singleton.mp ((mem_insert.mp e).resolve_left (mem_erase.mp h).1)
  have f := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injOn inj,size] at f

theorem Bags.bound (d : Bags F M s G R Z) : (toll F M s G R Z).card ≤ Z.card := by
  classical
  let link (T : Finset α) (l : ι) := T ∈ trades G l
  let W := toll F M s G R Z
  have top : ∀ T ∈ W, 3 ≤ (Z.bipartiteAbove link T).card := by
    intro T f
    obtain ⟨r,u,l,a,i,h,rfl⟩ := (mem_filter.mp f).2
    exact d.above u a h _ (fun g z w => by rw [mem_bipartiteAbove];exact ⟨z,w⟩)
  have low : ∀ l ∈ Z, (W.bipartiteBelow link l).card ≤ 3 := by
    intro l z
    have n : (trades G l).card ≤ 3 := card_image_le.trans (d.has z).2.2.1.le
    refine (card_le_card ?_).trans n
    intro T f
    rw [mem_bipartiteBelow] at f
    exact f.2
  have q := double_bound _ _ _ _ _ top low
  change W.card ≤ Z.card
  omega

theorem Bags.general (d : Bags F M s G R Z) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 2 * Z.card ∧ ∀ l ∈ Z, Honour G C l := by
  let A := Z.image (plate G)
  have u : Uniform 3 A := by
    intro U h
    obtain ⟨l,z,rfl⟩ := mem_image.mp h
    exact (d.has z).2.2.1
  refine ⟨A ∪ toll F M s G R Z,union_uniform u d.three,?_,?_⟩
  · have c : A.card ≤ Z.card := card_image_le
    have w := d.bound
    have n := card_union_le A (toll F M s G R Z)
    omega
  intro l z
  obtain ⟨r,u,a⟩ := d.live z
  exact a.bilateral (mem_union_left _ (mem_image_of_mem _ z))
    (fun i h => mem_union_right _ (d.pays u a h))

end Sauer.Products.Main
