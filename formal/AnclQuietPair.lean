import AnclThird
import AnclClean

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.FourUse
variable {α : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B W G E : Finset α}
variable {p q l n u v r y x : Slot α} {s : Panel α} {w : Loom α}
variable {Q : Finset (Slot α)} {ρ : Finset α → Finset α → Prop}
variable {τ : Routing α}
/-- The two surviving single senders can be paired because they
already have an edge and neither is the repeated sender. -/
theorem remove_using_pair (g : Full M F w Q) (t : T ∈ page M F w.s U)
    (e : (page M F w.s U).erase T = {P,B,A}) (i : send w.s P ∈ Q) (j : send w.s B ∈ Q)
    (n : send w.s P ≠ send w.s B) (s : send w.s P ≠ send w.s T)
    (r : send w.s B ≠ send w.s T) (v : send w.s A = send w.s T) :
    Removed M F w T U := by
  have pb : P ≠ B := fun h => n (congrArg (send w.s) h)
  have pa : P ≠ A := fun h => s ((congrArg (send w.s) h).trans v)
  have ba : B ≠ A := fun h => r ((congrArg (send w.s) h).trans v)
  refine ⟨duo P B,.three P B A e pb pa ba n,?_⟩
  rintro X Y (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact remove_outside (g.2.2 _ i _ j n) t s
  exact remove_outside (g.2.2 _ j _ i n.symm) t r

theorem repeated_other (v : Repeated M F w U p) (e : send w.s T = p) :
    ∃ A ∈ page M F w.s U, A ≠ T ∧ send w.s A = send w.s T := by
  obtain ⟨A,i,B,j,n,x,y⟩ := v
  by_cases f : A = T
  · exact ⟨B,j,fun d => n (f.trans d.symm),y.trans e.symm⟩
  exact ⟨A,i,f,x.trans e.symm⟩

theorem page_remove_three (a : Bounds M F) (b : Sound M F w)
    (t : T ∈ page M F w.s U) (x : P ∈ page M F w.s U) (y : B ∈ page M F w.s U)
    (z : A ∈ page M F w.s U)
    (n : send w.s P ≠ send w.s B) (s : send w.s P ≠ send w.s T)
    (r : send w.s B ≠ send w.s T) (v : send w.s A = send w.s T) (d : A ≠ T) :
    (page M F w.s U).erase T = {P,B,A} := by
  have pb : P ≠ B := fun h => n (congrArg (send w.s) h)
  have pa : P ≠ A := fun h => s ((congrArg (send w.s) h).trans v)
  have ba : B ≠ A := fun h => r ((congrArg (send w.s) h).trans v)
  symm
  apply eq_of_subset_of_card_le
  · rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_erase.mpr ⟨fun h => s (congrArg (send w.s) h),x⟩,
      mem_erase.mpr ⟨fun h => r (congrArg (send w.s) h),y⟩,mem_erase.mpr ⟨d,z⟩⟩
  rw [card_erase_of_mem t,card_eq_three.mpr ⟨P,B,A,pb,pa,ba,rfl⟩]
  have x := page_size b.panel a.maximum a.uniform a.bound U
  omega

end Sauer.Anchors
