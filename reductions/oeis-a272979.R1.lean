import OMAStatements.S_oeis_a272979

-- Credit: @alchemist2014
-- A272979: separate the finite coefficient certificate from global representation.
namespace OMA.R_oeis_a272979_R1
open OMA.S_oeis_a272979

def H1 : Prop :=
  (∀ a b c d : Fin 17, 0 < a.val → 0 < b.val → 0 < c.val → 0 < d.val →
    a.val ≤ b.val → (fun (a b c d bound : ℕ) => ∀ n ≤ bound, (fun (a b c d n : ℕ) => ∃ x y z w : ℕ, n = a*x^2 + b*y^2 + c*z^3 + d*w^4) a b c d n) a.val b.val c.val d.val 15 →
    a.val < 16 ∧ b.val < 16 ∧ c.val < 16 ∧ d.val < 16) ∧
  (∀ a b c d : Fin 16, 0 < a.val → 0 < b.val → 0 < c.val → 0 < d.val →
    a.val ≤ b.val → ((fun (a b c d bound : ℕ) => ∀ n ≤ bound, (fun (a b c d n : ℕ) => ∃ x y z w : ℕ, n = a*x^2 + b*y^2 + c*z^3 + d*w^4) a b c d n) a.val b.val c.val d.val 824 ↔
    (a.val,b.val,c.val,d.val) ∈ known))

def H2 : Prop :=
  ∀ a b c d : ℕ, (a,b,c,d) ∈ known → ∀ n : ℕ, 824 < n → (fun (a b c d n : ℕ) => ∃ x y z w : ℕ, n = a*x^2 + b*y^2 + c*z^3 + d*w^4) a b c d n

theorem capTerm (a x : ℕ) (h : a*x ≤ 15) : min a 16*x = a*x := by
  by_cases ha : a ≤ 16
  · rw [min_eq_left ha]
  · have hx : x = 0 := by
      by_contra hh
      have : 1 ≤ x := by omega
      have := Nat.mul_le_mul_left a this
      omega
    simp [hx]

theorem capSmall (a b c d : ℕ) (h : (fun (a b c d bound : ℕ) => ∀ n ≤ bound, (fun (a b c d n : ℕ) => ∃ x y z w : ℕ, n = a*x^2 + b*y^2 + c*z^3 + d*w^4) a b c d n) a b c d 15) :
    (fun (a b c d bound : ℕ) => ∀ n ≤ bound, (fun (a b c d n : ℕ) => ∃ x y z w : ℕ, n = a*x^2 + b*y^2 + c*z^3 + d*w^4) a b c d n) (min a 16) (min b 16) (min c 16) (min d 16) 15 := by
  intro n hn
  obtain ⟨x,y,z,w,he⟩ := h n hn
  refine ⟨x,y,z,w,?_⟩
  rw [capTerm a (x^2) (by omega), capTerm b (y^2) (by omega),
      capTerm c (z^3) (by omega), capTerm d (w^4) (by omega), ← he]

theorem smallCoefficients (h : H1) (a b c d : ℕ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (hab : a≤b) (hcover : (fun (a b c d bound : ℕ) => ∀ n ≤ bound, (fun (a b c d n : ℕ) => ∃ x y z w : ℕ, n = a*x^2 + b*y^2 + c*z^3 + d*w^4) a b c d n) a b c d 15) :
    a<16 ∧ b<16 ∧ c<16 ∧ d<16 := by
  have bounds := h.1 ⟨min a 16, by omega⟩ ⟨min b 16, by omega⟩
    ⟨min c 16, by omega⟩ ⟨min d 16, by omega⟩
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (min_le_min_right 16 hab) (capSmall a b c d hcover)
  change min a 16 < 16 ∧ min b 16 < 16 ∧ min c 16 < 16 ∧ min d 16 < 16 at bounds
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in

theorem knownBounds : ∀ t ∈ known, t.1 < 16 ∧ t.2.1 < 16 ∧ t.2.2.1 < 16 ∧ t.2.2.2 < 16 := by
  decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272979.main := by
  intro hfin hglobal a b c d ha hb hc hd hab
  constructor
  · intro h
    have hbnd : (fun (a b c d bound : ℕ) => ∀ n ≤ bound, (fun (a b c d n : ℕ) => ∃ x y z w : ℕ, n = a*x^2 + b*y^2 + c*z^3 + d*w^4) a b c d n) a b c d 824 := fun n _ => h n
    obtain ⟨ba,bb,bc,bd⟩ := smallCoefficients hfin a b c d ha hb hc hd hab (fun n _ => h n)
    exact (hfin.2 ⟨a,ba⟩ ⟨b,bb⟩ ⟨c,bc⟩ ⟨d,bd⟩ ha hb hc hd hab).mp hbnd
  · intro ht n
    by_cases hn : n ≤ 824
    · obtain ⟨ba,bb,bc,bd⟩ := knownBounds (a,b,c,d) ht
      exact ((hfin.2 ⟨a,ba⟩ ⟨b,bb⟩ ⟨c,bc⟩ ⟨d,bd⟩ ha hb hc hd hab).mpr ht) n hn
    · exact hglobal a b c d ht n (by omega)

end OMA.R_oeis_a272979_R1
