import AnclRound
import AnclColour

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
theorem three_order (h : Q.card = 3) (a : x ∈ Q) (c : Fin 3) :
    ∃ f : Fin 3 → β, Function.Injective f ∧ (∀ d, f d ∈ Q) ∧ f c = x := by
  classical
  obtain ⟨p,k,t⟩ := one_each h.ge
  have eq : univ.image p = Q := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun _ _ => t _))
    (by rw [card_image_of_injective _ k,card_univ,Fintype.card_fin,h])
  obtain ⟨d,_,y⟩ := mem_image.mp (eq.symm ▸ a)
  exact ⟨fun i => p (Equiv.swap c d i),k.comp (Equiv.swap c d).injective,
    fun _ => t _,(congrArg p (Equiv.swap_apply_left c d)).trans y⟩

theorem paid_round (h : Q.card = 4) (a : x ∈ Q) (b : y ∈ Q) (n : x ≠ y)
    (yes : direct) (k : S ∈ buy c) (l : S ⊆ face x ∪ face y) :
    ∃ O, Round M F Q row face demand buy ∅ direct 4 O := by
  classical
  obtain ⟨f,t,r,g⟩ := three_order (Q := Q.erase y) (by rw [card_erase_of_mem b,h])
    (mem_erase.mpr ⟨n,a⟩) c
  let O := fun d => if d = c then insert y ({f d} : Finset β) else {f d}
  have rule (z d) : z ∈ O d ↔ z = f d ∨ (z = y ∧ d = c) := by
    unfold O
    split <;> simp only [mem_insert,mem_singleton] <;> grind
  refine ⟨O,?_,?_,?_,?_,?_⟩
  · intro d z i
    rcases (rule _ _).mp i with eq|⟨eq,_⟩
    · exact eq.symm ▸ mem_of_mem_erase (r d)
    exact eq.symm ▸ b
  · have size (d) : (O d).card = 1 + (if d = c then 1 else 0) := by
      have j := (mem_erase.mp (r d)).1
      unfold O
      split <;> simp only [card_singleton,card_insert_of_notMem
        (show y ∉ ({f d} : Finset β) from fun e => j (mem_singleton.mp e).symm)]
    simp_rw [size]
    rw [sum_add_distrib]
    simp
  · intro d e z i j
    have m₀ := (mem_erase.mp (r d)).1
    have m₁ := (mem_erase.mp (r e)).1
    have := (rule z d).mp i
    have := (rule z e).mp j
    left
    by_contra v
    have f₀ : f d ≠ f e := fun g => v (t g)
    grind
  · intro d z i w j v
    have m := (rule z d).mp i
    have o := (rule w d).mp j
    have e : d = c := by grind
    subst d
    refine ⟨yes,S,k,?_⟩
    rcases m with i|⟨i,_⟩ <;> rcases o with j|⟨j,_⟩
    · exact (v (i.trans j.symm)).elim
    · rw [i,g,j]
      exact l
    · rw [i,j,g,union_comm]
      exact l
    exact (v (i.trans j.symm)).elim
  simp

end Sauer.Anchors
