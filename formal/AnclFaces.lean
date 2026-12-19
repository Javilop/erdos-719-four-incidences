import AnclExtended

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.FourUse
variable {α : Type*} [DecidableEq α]
variable {M F N : Family α} {U T P W S : Finset α} {d e : α}
/-- The definitions of Section 1 without the one-point difference
presentation used by the internal packing library. -/
def Shares (U W : Finset α) : Prop :=
  ∃ S : Finset α, S.card = 3 ∧ S ⊆ U ∧ S ⊆ W

def FacePacking (M : Family α) : Prop :=
  ∀ U ∈ M, ∀ W ∈ M, U ≠ W → ¬Shares U W

def Largest (F M : Family α) : Prop :=
  M ⊆ F ∧ FacePacking M ∧ ∀ N ⊆ F, FacePacking N → N.card ≤ M.card

def markedFaces (F M : Family α) (U : Finset α) : Family α := by
  classical
  exact (U.powersetCard 3).filter fun S => ∃ T ∈ F, T ∉ M ∧ S ⊆ T ∧
    ∀ W ∈ M, Shares W T → W = U

def copies (F : Family α) (S : Finset α) := (F.filter fun T => S ⊆ T).card

def IncidenceTest (F M : Family α) : Prop :=
  ∀ U ∈ M, ∀ S : Finset α, S.card = 3 → S ⊆ U →
    copies F S ≤ if (markedFaces F M U).card ≤ 1 then 4 else 3

theorem shares_iff (u : U.card = 4) (v : W.card = 4) : Shares U W ↔ Touch U W := by
  constructor
  · rintro ⟨S,h,k,l⟩
    exact touching_face (u.trans v.symm) (by rw [u,h]) k l
  exact fun t => t.common u

theorem face_packing_iff (s : Uniform 4 F) (e : M ⊆ F) : FacePacking M ↔ Packed M := by
  constructor
  · intro j U i W t f
    by_contra n
    exact j U i W t n ((shares_iff (s U (e i)) (s W (e t))).mpr f)
  intro j U i W t n v
  exact n (j U i W t ((shares_iff (s U (e i)) (s W (e t))).mp v))

theorem largest_iff (s : Uniform 4 F) : Largest F M ↔ MaximalSize F M := by
  constructor
  · rintro ⟨e,h,g⟩
    exact ⟨e,(face_packing_iff s e).mp h,fun _ n t => g _ n ((face_packing_iff s n).mpr t)⟩
  rintro ⟨e,h,g⟩
  exact ⟨e,(face_packing_iff s e).mpr h,fun _ n t => g _ n ((face_packing_iff s n).mp t)⟩

theorem marked_faces (U S : Finset α) (F M : Family α) :
    S ∈ markedFaces F M U ↔ S ⊆ U ∧ S.card = 3 ∧ ∃ T ∈ F, T ∉ M ∧ S ⊆ T ∧
      ∀ W ∈ M, Shares W T → W = U := by
  classical
  simp only [markedFaces,mem_filter,mem_powersetCard,and_assoc]

end Sauer.Anchors
