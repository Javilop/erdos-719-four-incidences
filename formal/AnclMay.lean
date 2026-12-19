import AnclPairRelease

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
variable {I : Finset α} {i j k l x y z : α} {tail : α → α} {wing : α → Finset α}
variable {p b' t' : α}
variable {step pigment : α → α}
open Sauer.Products

variable {B' I' : Finset α} {e' d' x' : α} {tail' step' pigment' : α → α}
variable {wing' : α → Finset α}
variable {S S' : Finset α}
variable {h h' u' : α}
variable {X X' : Family α}
variable {J : Finset α} {v' s' : α}
variable {Y₀ Y₁ : Family α} {a' w' : α}
theorem MayRelease.payload (p : MayRelease M F W U S X X') :
    S.Nonempty ∧ S.card = 3 ∧ W ∈ M ∧ (marks M F W).Nonempty ∧
      ∀ P, Private M F W P → S ⊆ P := by
  obtain ⟨B,a,s,h,u,w,rfl,q⟩ := p
  obtain ⟨P,l,o,_⟩ := q.privateAt
  have n : s ∉ B := fun z => q.tip (q.core z)
  exact ⟨insert_nonempty _ _,by rw [card_insert_of_notMem n,q.two],q.offer.bridge.left.1,
    ⟨a,marked.mpr ⟨o.hole,P,l,o.not_hole⟩⟩,fun _ k => q.shown k⟩

theorem MayRelease.no_shared (p : MayRelease M F W U S X X')
    (q : MayRelease M F W T S' Y₀ Y₁)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Apart X' Y₁) (g : Apart X Y₁) : False := by
  obtain ⟨_,_,_,_,_,_,_,s⟩ := p
  obtain ⟨_,_,_,_,_,_,_,t⟩ := q
  exact s.no_shared t m sz z g

theorem MayRelease.no_free (p : MayRelease M F W U S X X')
    (q : FreeArms M F W Y₀ b y) (o : Owner W P b y) (l : Private M F W P)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Apart Y₀ X') : False := by
  obtain ⟨_,_,_,_,_,_,_,a⟩ := p
  exact a.no_free q o l m sz z

theorem Companion.base (p : Companion M F W U B a x h u w X X') : U ∩ insert x B = B := by
  obtain ⟨_,_,_,_,_,s,_⟩ := p.source
  apply Subset.antisymm
  · intro l k
    obtain ⟨u,v⟩ := mem_inter.mp k
    exact (mem_insert.mp v).resolve_left (fun f => s.out (f ▸ u))
  exact subset_inter s.core (subset_insert _ _)

theorem MayRelease.unique (p : MayRelease M F W U S X X')
    (q : MayRelease M F T U S Y₀ Y₁) (sz : Uniform 4 F)
    (z : Apart X' Y₁) (g : Apart X Y₁) : False := by
  obtain ⟨B,a,s,h,u,w,k,v⟩ := p
  obtain ⟨A,b,t,j,l,i,f,r⟩ := q
  have e : B = A := v.base.symm.trans ((congrArg (fun Z => U ∩ Z)
    (k.symm.trans f)).trans r.base)
  subst A
  exact v.unique r sz z g

end Sauer.Anchors
