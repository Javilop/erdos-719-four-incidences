import AnclFaces

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.FourUse
variable {α : Type*} [DecidableEq α]
variable {M F N : Family α} {U T P W S : Finset α} {d e : α}
theorem face_of_erase (s : S.card = 3) (u : U.card = 4) (m : S ⊆ U) :
    ∃ d ∈ U, S = U.erase d := by
  obtain ⟨d,i,j⟩ : ∃ d ∈ U, d ∉ S := by
    by_contra! h
    have := card_le_card (show U ⊆ S from fun _ i => h _ i)
    omega
  exact ⟨d,i,eq_of_subset_of_card_le
    (fun _ x => mem_erase.mpr ⟨fun e => j (e ▸ x),m x⟩)
    (by rw [card_erase_of_mem i,s,u])⟩

theorem marks_image (m : MaximalSize F M) (s : Uniform 4 F) (i : U ∈ M) :
    markedFaces F M U = (marks M F U).image (U.erase ·) := by
  have u := s U (m.1 i)
  ext S
  rw [marked_faces,mem_image]
  constructor
  · rintro ⟨k,d,T,h,n,x,f⟩
    obtain ⟨a,j,rfl⟩ := face_of_erase d u k
    have o : a ∉ T := by
      intro l
      have g : U ⊆ T := by
        intro z t
        by_cases e : z = a
        · exact e.symm ▸ l
        exact x (mem_erase.mpr ⟨e,t⟩)
      exact n ((eq_of_subset_of_card_le g ((s T h).trans u.symm).le) ▸ i)
    have z : Private M F U T :=
      ⟨h,n,(shares_iff u (s T h)).mp ⟨_,d,k,x⟩,
        fun W j e => f W j ((shares_iff (s W (m.1 j)) (s T h)).mpr e)⟩
    exact ⟨_,marked.mpr ⟨j,T,z,o⟩,rfl⟩
  rintro ⟨d,h,rfl⟩
  obtain ⟨j,T,t,l⟩ := marked.mp h
  exact ⟨erase_subset _ _,by rw [card_erase_of_mem j,u],T,t.mem,t.out,t.hit.side j l,
    fun W a e => t.only W a ((shares_iff (s W (m.1 a)) (s T t.mem)).mp e)⟩

theorem marks_count (m : MaximalSize F M) (s : Uniform 4 F) (i : U ∈ M) :
    (markedFaces F M U).card = (marks M F U).card := by
  rw [marks_image m s i]
  apply card_image_of_injOn
  intro d h e _ t
  by_contra n
  have v : d ∈ U.erase e := mem_erase.mpr ⟨n,mark_sub h⟩
  change U.erase d = U.erase e at t
  rw [← t] at v
  exact notMem_erase _ _ v

theorem literal_test (m : MaximalSize F M) (s : Uniform 4 F) :
    IncidenceTest F M ↔ Bounded F M := by
  constructor
  · intro j U i d k
    have g := j U i (U.erase d) (by rw [card_erase_of_mem k,s U (m.1 i)]) (erase_subset _ _)
    rw [marks_count m s i] at g
    exact g
  intro j U i S h t
  obtain ⟨d,k,rfl⟩ := face_of_erase h (s U (m.1 i)) t
  rw [marks_count m s i]
  exact j U i d k

theorem literal_bounds : Bounds M F ↔ Uniform 4 F ∧ Largest F M ∧ IncidenceTest F M := by
  constructor
  · intro a
    exact ⟨a.uniform,(largest_iff a.uniform).mpr a.maximum,(literal_test a.maximum a.uniform).mpr a.bound⟩
  rintro ⟨s,t,b⟩
  have m := (largest_iff s).mp t
  exact ⟨m,s,(literal_test m s).mp b⟩

end Sauer.Anchors
