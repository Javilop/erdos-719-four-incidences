import AnclMoney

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
abbrev Dispatch.tag (_p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) :=
  receipts common origin
    (usePart (thinPart M F L slots row target) job .companion)

abbrev Dispatch.asks (_p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (demand : Finset α → Fin 3) :=
  price M F slots row common x₀
    (usePart (thinPart M F L slots row target) job .companion) demand

abbrev Dispatch.score (_p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (demand : Finset α → Fin 3) :=
  amount M F slots row common x₀ (reserves M F L slots row common target)
    (usePart (thinPart M F L slots row target) job .companion)
    (usePart (thinPart M F L slots row target) job .hall)
    (usePart (thinPart M F L slots row target) job .paid) origin demand

abbrev Dispatch.credits (_p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) :=
  coin (reserves M F L slots row common target)
    (usePart (thinPart M F L slots row target) job .companion)
    (usePart (thinPart M F L slots row target) job .hall) origin

abbrev Dispatch.want (_p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (demand : Finset α → Fin 3) :=
  intent M F slots row common
    (usePart (thinPart M F L slots row target) job .paid) demand

abbrev Dispatch.releaseRows (_p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) :=
  cuts M F slots row common
    (usePart (thinPart M F L slots row target) job .companion) x₀

theorem credit_total (g : K ⊆ L) (r : C₀ ⊆ L) (s : H₀ ⊆ L)
    (h : C₀.image origin ⊆ K) (i : Set.InjOn origin C₀) :
    (∑ u ∈ L, coin K C₀ H₀ origin u) = K.card + H₀.card := by
  have count (V : Finset ι) (l : V ⊆ L) :
      ∑ u ∈ L, (if u ∈ V then 1 else 0 : ℕ) = V.card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,inter_eq_right.mpr l]
  unfold coin
  rw [sum_add_distrib,sum_add_distrib,count _ (sdiff_subset.trans g),count _ r,count _ s,
    card_sdiff_of_subset h,card_image_of_injOn i]
  have z := card_le_card h
  rw [card_image_of_injOn i] at z
  omega

theorem Dispatch.tally (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (sz : Uniform 4 F) :
    (∑ u ∈ L, p.credits u) =
      (reserves M F L slots row common target).card + (usePart (thinPart M F L slots row target) job .hall).card :=
  credit_total (fun _ q => (mem_reserves.mp q).1) (fun _ q => in_live q) (fun _ q => in_live q)
    (image_subset_iff.mpr fun _ q => (p.of_companion q).1) (p.one_companion sz)

end Sauer.Anchors
