import AnclRound

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α} {X X' : Family α}
open Sauer.Products
variable {S : Finset α}
variable {ι : Type*} {L K T₀ : Finset ι} {slots : ι → Finset β} {links : ι → Family α}
variable {chosen : ι → β} {common target : ι → Finset α} {u v t₀ r₀ : ι}
variable {S₁ : Finset α}
variable {x₀ y₀ : ι → β} {origin : ι → ι}
variable {job : ι → Job} {keep : ι → β}
variable {kind : Job} {r' : ι → Finset α}
variable {U' : Finset α}
open scoped Classical
variable {demand : Finset α → Fin 3} {C₀ P₀ H₀ : Finset ι}
variable {W : Finset α} {O : Fin 3 → Finset β} {R₀ : Family α}
variable {buy : Fin 3 → Family α} {direct : Prop} {count : ℕ} {c c' : Fin 3}
theorem lateral_round (n : 3 ≤ (spotted M F row Q).card) :
    ∃ O, Round M F Q row face demand buy ((spotted M F row Q).image row) direct
      (payable (spotted M F row Q) (blockedBy row demand)).card O ∧
      ∀ c, O c ⊆ spotted M F row Q := by
  let V := spotted M F row Q
  let D := payable V (blockedBy row demand)
  obtain ⟨pick,t,k⟩ := lateral V n (blockedBy row demand)
  let O := fun c => if c ∈ D then ({pick c} : Finset β) else ∅
  have rule (c x) : x ∈ O c ↔ c ∈ D ∧ x = pick c := by
    unfold O
    split <;> simp only [mem_singleton,notMem_empty] <;> grind
  have sub (c) : O c ⊆ V := by
    intro x h
    obtain ⟨r,o⟩ := (rule _ _).mp h
    exact o.symm ▸ (k _ r).1
  refine ⟨O,⟨fun _ _ h => (mem_spotted.mp (sub _ h)).1,?_,?_,?_,?_⟩,sub⟩
  · have size (c) : (O c).card = if c ∈ D then 1 else 0 := by
      unfold O
      split <;> simp
    simp_rw [size]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]
  · intro c d x i j
    obtain ⟨a,g⟩ := (rule _ _).mp i
    obtain ⟨b,h⟩ := (rule _ _).mp j
    exact .inl (t a b (g.symm.trans h))
  · intro c x h y k n
    exact (n (((rule _ _).mp h).2.trans ((rule _ _).mp k).2.symm)).elim
  intro W f
  obtain ⟨x,g,rfl⟩ := mem_image.mp f
  refine ⟨x,(mem_spotted.mp g).1,rfl,?_⟩
  intro i
  obtain ⟨h,z⟩ := (rule _ _).mp i
  apply (k _ h).2
  unfold blockedBy
  rw [← z]

end Sauer.Anchors
