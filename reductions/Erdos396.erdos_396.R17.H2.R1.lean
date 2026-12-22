import OMAReductions.R_Erdos396_erdos_396_R17

/-! # Cofactor carries and conditional densities for Erdős 396 -/

namespace OMA.R_Erdos396_erdos_396_R17_H2_R1

open Finset

/- A cofactor passes if doubling it produces a carry at some base-p position.
The two counting questions concern its marginal frequency and the loss from
conditioning on earlier shifts. Only the marginal bound needs uniformity in B. -/

open scoped Classical

def H1 : Prop :=
  ∀ p m i a : ℕ, p.Prime → i < p → 0 < a → p ^ a ≤ 2 * (m % p ^ a) →
    p ∣ (p * m + i).centralBinom

theorem carry : H1 := by
  intro p m i a hp hi ha h
  let n := p * m + i
  have e : n % p ^ (a + 1) = p * (m % p ^ a) + i := by
    rw [pow_succ', show n = p * (m % p ^ a) + i + p * p ^ a * (m / p ^ a) by
      dsimp [n]
      conv => lhs; arg 1; arg 2; rw [← Nat.mod_add_div m (p ^ a)]
      ring, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have l := Nat.mul_le_mul_left p (Nat.mod_lt m (pow_pos hp.pos a))
    rw [Nat.mul_succ] at l
    omega
  apply Nat.dvd_of_factorization_pos
  change n.centralBinom.factorization p ≠ 0
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n+n) < Nat.log p (n+n) + a + 2 by omega)]
  apply ne_of_gt
  apply Finset.card_pos.mpr
  refine ⟨a+1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  rw [e, pow_succ']
  nlinarith [Nat.mul_le_mul_left p h]

/-- A positive lower density for individual translates, uniformly for large buffers. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c b : ℕ, 0 < c ∧ ∀ B : ℕ, b ≤ B →
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T →
    let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
    let S := fun i : ℕ => (range T).filter fun t =>
      let x := M * (t + 1) - 1 - i
      ∀ p : ℕ, p.Prime → B < p → p ∣ x →
        ∃ a : ℕ, 0 < a ∧ p ^ a ≤ 2 * ((x / p) % p ^ a)
    ∀ i : ℕ, i ≤ k → T ≤ c * (S i).card

/-- Conditioning on a prefix costs at most a factor two relative to the marginal.
This inequality is vacuous when the prefix or the marginal is empty. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ B : ℕ, b ≤ B → ∃ N : ℕ, ∀ T : ℕ, N ≤ T →
    let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
    let S := fun i : ℕ => (range T).filter fun t =>
      let x := M * (t + 1) - 1 - i
      ∀ p : ℕ, p.Prime → B < p → p ∣ x →
        ∃ a : ℕ, 0 < a ∧ p ^ a ≤ 2 * ((x / p) % p ^ a)
    let F := fun j : ℕ => (range T).filter fun t => ∀ i : ℕ, i < j → t ∈ S i
    ∀ j : ℕ, j ≤ k → (F j).card * (S j).card ≤
      2 * T * (F (j+1)).card

lemma density {k T c : ℕ} (S : ℕ → Finset ℕ) (ht : 0 < T)
    (u : ∀ i : ℕ, i ≤ k → T ≤ c * (S i).card)
    :
    let F := fun j : ℕ => (range T).filter fun t => ∀ i : ℕ, i < j → t ∈ S i
    (∀ j : ℕ, j ≤ k → (F j).card * (S j).card ≤
      2 * T * (F (j+1)).card) →
    ∀ j : ℕ, j ≤ k+1 → T ≤ (2*c)^j * (F j).card := by
  intro F v j hj
  induction j with
  | zero => simp [F]
  | succ j ih =>
    have l : (F j).card ≤ 2*c*(F (j+1)).card := by
      apply le_of_mul_le_mul_left _ ht
      calc
        _ ≤ (c * (S j).card) * (F j).card :=
          Nat.mul_le_mul_right _ (u j (by omega))
        _ = c * ((F j).card * (S j).card) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left c (v j (by omega))).trans_eq (by ring)
    rw [pow_succ, mul_assoc]
    exact (ih (by omega)).trans (Nat.mul_le_mul_left _ l)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R17.H2 := by
  intro pay marginal corr k
  obtain ⟨c,b,hc,u⟩ := marginal k
  obtain ⟨d,v⟩ := corr k
  let D := (2*c)^(k+1)
  let A := D*(k+1)
  let B := b+d+2*k+2+4*A
  have hb : 2*k+2 ≤ B := by unfold B; omega
  obtain ⟨r,hr⟩ := u B (by unfold B; omega)
  obtain ⟨s,hs⟩ := v B (by unfold B; omega)
  let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  let L := M*B+r+s+2
  let T := B*L
  have bp : 0 < B := by omega
  have lt : L ≤ T := Nat.le_mul_of_pos_left _ bp
  have lp : 1 < L := by unfold L; omega
  have ht : 0 < T := by omega
  have rootBound : Nat.sqrt (M*T) ≤ L := by
    apply le_trans (Nat.sqrt_le_sqrt (m := M*T) (n := L*L) ?_) (by simp)
    unfold T
    rw [← mul_assoc]
    have h := Nat.mul_le_mul_right L (show M*B ≤ L by unfold L; omega)
    exact h
  let S := fun i : ℕ => (range T).filter fun t =>
    let x := M * (t + 1) - 1 - i
    ∀ p : ℕ, p.Prime → B < p → p ∣ x →
      ∃ a : ℕ, 0 < a ∧ p ^ a ≤ 2 * ((x / p) % p ^ a)
  let F := fun j : ℕ => (range T).filter fun t => ∀ i : ℕ, i < j → t ∈ S i
  refine ⟨B,hb,T,F (k+1),fun t h => (mem_filter.mp h).1, ?_, ?_⟩
  · have den := density S ht (hr T (by unfold L at lt; omega))
      (hs T (by unfold L at lt; omega)) (k+1) le_rfl
    refine lt_of_mul_lt_mul_left (a := D) ?_ (Nat.zero_le _)
    apply lt_of_lt_of_le _ den
    change D * ((k+1)*(T/B+Nat.sqrt (M*T)+1)) < T
    rw [← mul_assoc, show T/B = L from Nat.mul_div_cancel_left L bp]
    change A * _ < B * L
    calc
      _ ≤ A * (4*L) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*A*L := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by unfold B; omega) (by omega)
  · intro t ht' p hp hbp n i hi hd
    have hit := (mem_filter.mp ht').2 i (by omega)
    have hx := (mem_filter.mp hit).2
    obtain ⟨a,ha,h⟩ := hx p hp hbp hd
    have eq := Nat.mul_div_cancel' hd
    constructor
    · have l : p ≤ 2*((n-i)/p) :=
        (Nat.le_self_pow (by omega : a ≠ 0) p).trans
          (h.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))
      rw [sq]
      nlinarith [Nat.mul_le_mul_left p l]
    · intro _
      have hm : k+2 ≤ M :=
        OMA.R_Erdos396_erdos_396_R17.primorial_pow_ge_succ_succ hb
      have hn : i ≤ n := by
        change i ≤ M*(t+1)-1
        exact Nat.le_sub_of_add_le ((show i+1 ≤ M by omega).trans
          (Nat.le_mul_of_pos_right M (Nat.succ_pos t)))
      have result := pay p ((n-i)/p) i a hp (by omega) ha h
      rwa [eq, Nat.sub_add_cancel hn] at result

end OMA.R_Erdos396_erdos_396_R17_H2_R1
