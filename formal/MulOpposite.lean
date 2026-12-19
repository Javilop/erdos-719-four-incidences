import MulCapacity

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {p q : Slot α}

theorem opposed (h : Packed M) (hu : U ∈ M) (hv : V ∈ M) (ne : U ≠ V)
    (sz : U.card = V.card) (o : Owner U T d y) (r : Owner V T e z) :
    V \ U = {e,y} ∧ e ≠ y := by
  have large : 2 ≤ (V \ U).card := by
    by_contra! a
    apply ne
    apply h U hu V hv
    have := card_sdiff_comm sz
    constructor <;> omega
  have sub : V \ U ⊆ ({e,y} : Finset α) := by
    intro x g
    obtain ⟨v,u⟩ := mem_sdiff.mp g
    by_cases t : x = e
    · exact mem_insert.mpr (.inl t)
    have w : x = y := (o.mem.mp (r.mem.mpr (.inr ⟨t,v⟩))).resolve_right (fun k => u k.2)
    exact mem_insert.mpr (.inr (mem_singleton.mpr w))
  have ey : e ≠ y := by
    intro f
    rw [f,pair_eq_singleton] at sub
    have l := card_le_card sub
    simp at l
    omega
  exact ⟨eq_of_subset_of_card_le sub (by simp [ey]; omega),ey⟩

theorem opposing (m : MaximalSize F M) (sz : Uniform k F)
    (hu : U ∈ M) (hv : V ∈ M) (ne : U ≠ V)
    (t : T ∈ entries F M U d) (r : T ∈ entries F M V e)
    (du : d ∈ U) (ev : e ∈ V) :
    ∃ y ∈ V \ U, V \ U = {e,y} ∧ e ≠ y ∧ T = insert y (U.erase d) := by
  obtain ⟨y,o⟩ := entry_owner m sz hu du t
  obtain ⟨z,k⟩ := entry_owner m sz hv ev r
  obtain ⟨eq,q⟩ := opposed m.2.1 hu hv ne ((sz _ (m.1 hu)).trans (sz _ (m.1 hv)).symm) o k
  exact ⟨y,by simp [eq],eq,q,o.eq⟩

theorem entry_distinct (m : MaximalSize F M) (sz : Uniform k F)
    (hu : U ∈ M) (du : d ∈ U)
    (t : T ∈ entries F M U d) (r : T ∈ entries F M U e) : d = e := by
  obtain ⟨y,o⟩ := entry_owner m sz hu du t
  by_contra n
  exact o.not_hole ((entry.mp r).2 (mem_erase.mpr ⟨n,du⟩))

theorem same_slot (m : MaximalSize F M) (sz : Uniform k F)
    (hp : p ∈ slots M F) (hq : q ∈ slots M F) (eq : p.1 = q.1)
    (a : T ∈ budget M F p) (b : T ∈ budget M F q) : p = q := by
  obtain ⟨d,u,t⟩ := debit.mp a
  obtain ⟨e,v,r⟩ := debit.mp b
  obtain ⟨du,_,x⟩ := tag_recovers hp u
  obtain ⟨_,_,y⟩ := tag_recovers hq v
  rw [← eq] at r y
  have ne := entry_distinct m sz (row_live hp) du t r
  rw [← ne] at y
  exact x.symm.trans y

theorem pair_slots (m : MaximalSize F M) (sz : Uniform k F) (hp : p ∈ slots M F)
    (light : Light M F p) (hv : V ∈ M) (ne : p.1 ≠ V)
    (t : T ∈ budget M F p) (r : T ∈ entries F M V x) (xv : x ∈ V)
    (a : P ∈ budget M F p) (b : P ∈ entries F M V y) (yv : y ∈ V)
    (d : T ≠ P) : V \ p.1 = {x,y} := by
  obtain ⟨z,u,_,_,f⟩ := exactly_free light
  rw [f] at t a
  obtain ⟨i,hi,e,h,eq⟩ := opposing m sz (row_live hp) hv ne t r u xv
  obtain ⟨j,hj,g,w,eq'⟩ := opposing m sz (row_live hp) hv ne a b u yv
  have ij : i ≠ j := by
    intro l
    exact d (by rw [eq,eq',l])
  rw [g,mem_insert,mem_singleton] at hi
  rw [e,hi.resolve_right ij]

end Sauer.FourUse
