import OMAReductions.R_oeis_a324296_R1
import Mathlib

/-!
# A324296: lifting two decimal digits at a time

Credit: @pankajarm. Source: https://oeis.org/A324296.
This extends @gblacher2's R1 (PR #151295). The affine lifting idea
is from @wzwzwz9394's desk note 2414773. We use a different, elementary
bound valid for both even and odd bases coprime to 5. Each pair of
new digits has at most 77 possible values, using just the first two
powers. The actual filter uses all sixteen.

The multiple-of-five argument below adapts @AtTheGallows's certificate
from PR #215527 (blob c8472e20169bbb6a257928912c3e92f152e1e9af),
based in part on @loisperrigon's note 1128129. We need it only above 200.
-/

namespace OMA.R_oeis_a324296_R1_H2_R1
open OMA.S_oeis_a324296

theorem repeat_of_block {N i : ℕ} (hlen : 10^(i+1) ≤ N)
    (hb : (N / 10^i % 100) % 11 = 0) : HasRepeat N := by
  refine ⟨i, (Nat.lt_digits_length_iff (by decide : 1 < 10) N).mpr hlen, ?_⟩
  rw [Nat.getD_digits N i (by decide), Nat.getD_digits N (i+1) (by decide),
    pow_succ, ← Nat.div_div_eq_div_mul]
  let x := N / 10^i
  have table : ∀ r : Fin 100, r.val % 11 = 0 → r.val % 10 = r.val / 10 := by decide +kernel
  have h := table ⟨x % 100, Nat.mod_lt _ (by decide)⟩ hb
  change (x%100)%10 = (x%100)/10 at h
  rw [Nat.mod_mod_of_dvd x (by decide : 10 ∣ 100)] at h
  exact h.trans (Nat.mod_mul_right_div_self x 10 10)

theorem transfer_hit {N x i : ℕ} (hlen : 10^(i+1) ≤ N)
    (hmod : N ≡ x [MOD 10^i*100]) (hb : (x/10^i % 100) % 11 = 0) : HasRepeat N := by
  apply repeat_of_block hlen
  have equal := congrArg (fun z : ℕ => z / 10^i)
    (show N % (10^i*100) = x % (10^i*100) from hmod)
  simp only [Nat.mod_mul_right_div_self] at equal
  rw [equal]
  exact hb

theorem residue_hit {m c L r j i : ℕ} (hm : 100 ≤ c*m) (hr : m ≡ r [MOD L])
    (hd : 10^i * 100 ∣ c^j * L) (hlen : 10^(i+1) ≤ 100^j)
    (hb : ((c*r)^j / 10^i % 100) % 11 = 0) : HasRepeat ((c*m)^j) := by
  apply transfer_hit (hlen.trans (Nat.pow_le_pow_left hm j)) _ hb
  simpa only [mul_pow] using (((hr.pow j).mul_left' (c^j)).of_dvd hd)

/-- A coarse modulus eliminates most residues. A finer modulus checks the remaining lifts. -/
theorem certified_cover (c A T J : ℕ) (remaining : List ℕ) (permit : ℕ → Prop)
    (hA : 0 < A) (hT : 0 < T) :
    let hit := fun L r : ℕ ↦ ∃ e : Fin J, ∃ d : Fin 13,
      10^d.val * 100 ∣ c^(e.val+1) * L ∧ 10^(d.val+1) ≤ 100^(e.val+1) ∧
      ((c*r)^(e.val+1) / 10^d.val % 100) % 11 = 0
    (∀ r : Fin A, permit r.val → r.val ∈ remaining ∨ hit A r.val) →
    (∀ a : Fin remaining.length, ∀ t : Fin T, hit (A*T) (remaining.get a + A*t.val)) →
    ∀ m : ℕ, 100 ≤ c*m → permit (m%A) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ HasRepeat ((c*m)^j) := by
  intro hit coarse fine m hm hp
  have finish (L r : ℕ) (hr : m ≡ r [MOD L]) (good : hit L r) :
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ HasRepeat ((c*m)^j) := by
    obtain ⟨e, d, hd, hlen, hb⟩ := good
    exact ⟨e.val+1, by omega, e.isLt, residue_hit hm hr hd hlen hb⟩
  rcases coarse ⟨m%A, Nat.mod_lt _ hA⟩ hp with listed | good
  · obtain ⟨a, ha⟩ := List.mem_iff_get.mp listed
    let t : Fin T := ⟨(m / A) % T, Nat.mod_lt _ hT⟩
    apply finish (A*T) (remaining.get a + A*t.val) _ (fine a t)
    rw [ha, ← Nat.mod_mul (a := A) (b := T) (x := m)]
    exact (Nat.mod_modEq m (A*T)).symm
  · exact finish A _ (Nat.mod_modEq m A).symm good

set_option maxRecDepth 12000 in
theorem twenty_five_large (m : ℕ) (hm : 100 ≤ 25*m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 13 ∧ HasRepeat ((25*m)^j) := by
  apply certified_cover 25 128 64 13 [1,9,17,23,41,43,53,55,73,75,85,87,105,111,119,127]
      (fun _ ↦ True) (by decide) (by decide) _ _ m hm trivial
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
theorem five_large (m : ℕ) (hm : 100 ≤ 5*m) (h5 : m % 5 ≠ 0) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat ((5*m)^j) := by
  have hr : (m % 640) % 5 ≠ 0 := by rwa [Nat.mod_mod_of_dvd m (by decide : 5 ∣ 640)]
  apply certified_cover 5 640 64 16
      [19,109,139,141,179,261,269,301,339,379,389,429,461,499,501,589,621,629]
      (fun t ↦ t%5 ≠ 0) (by decide) (by decide) _ _ m hm hr
  · decide +kernel
  · decide +kernel

/-- Extension of the lower d digits by one base-100 block is affine on every power. -/
def H1 : Prop :=
  ∀ n d k : ℕ, 2 ≤ d → 1 ≤ k →
    let M := 10^d
    let r := n % M
    let t := n / M % 100
    n^k / M % 100 = (r^k / M + k*r^(k-1)*t) % 100

/-- The restrictions from the base and its square leave at most 77 choices.
Here a is the preceding digit of the base and c is the carry from squaring. -/
def H2 : Prop :=
  ∀ r c a : ℕ, ¬ 5 ∣ r → a < 10 →
    ((Finset.range 100).filter (fun t => t % 10 ≠ a ∧ t % 11 ≠ 0 ∧
      ((c + 2*r*t) % 100) % 11 ≠ 0)).card ≤ 77

/-- Count all surviving residues at once without padding an input on the left. -/
def H3 : Prop :=
  ∀ F : ℕ → ℕ → Finset ℕ, (∀ i r, (F i r).card ≤ 77) → ∀ j : ℕ,
    ((Finset.range (100^(j+1))).filter (fun n => ¬ 5 ∣ n ∧ ∀ i ∈ Finset.range j,
      n / 100^(i+1) % 100 ∈ F i (n % 100^(i+1)))).card ≤ 80 * 77^j

/-- Remaining search. At each scale, take only the first 80·77^j surviving
endings in increasing order, and allow one optional leading digit. -/
def H4 : Prop :=
  let F := fun (i r : ℕ) =>
    if 5 ∣ r then (∅ : Finset ℕ) else
    (Finset.range 100).filter (fun t =>
      t % 10 ≠ r / (10*100^i) % 10 ∧ t % 11 ≠ 0 ∧
      ∀ k ∈ Finset.Icc 2 16,
        let z := (r^k / 100^(i+1) + k*r^(k-1)*t) % 100
        z % 11 ≠ 0 ∧ z % 10 ≠ r^k / (10*100^i) % 10)
  ∀ j : ℕ,
    let S := (Finset.range (100^(j+1))).filter (fun n => ¬ 5 ∣ n ∧ ∀ i ∈ Finset.range j,
      n / 100^(i+1) % 100 ∈ F i (n % 100^(i+1)))
    ∀ r ∈ (S.sort (· ≤ ·)).take (80 * 77^j), ∀ a : ℕ, a < 10 →
      let n := r + 100^(j+1)*a
      200 < n → 10*100^j ≤ n → ¬ HasRepeat n →
      (∀ k : ℕ, 1 ≤ k → k ≤ 16 → ((n % 100)^k % 100) % 11 ≠ 0) →
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ 16 ∧ HasRepeat (n^k)

private lemma block (n i : ℕ) (h : 10*100^(i+1) ≤ n) (hn : ¬ HasRepeat n) :
    (n / 100^(i+1) % 100) % 11 ≠ 0 ∧
    (n / 100^(i+1) % 100) % 10 ≠ n / (10*100^i) % 10 := by
  have e : 10^(2*(i+1)) = 100^(i+1) := by rw [pow_mul]; rfl
  refine ⟨fun a => hn (repeat_of_block (i := 2*(i+1)) ?_ (by rwa [e])), ?_⟩
  · rw [pow_succ, e, mul_comm]; exact h
  intro a
  apply hn
  refine ⟨2*i+1, (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr ?_, ?_⟩
  · rw [show 2*i+1+1 = 2*(i+1) by omega, e]; omega
  rw [Nat.getD_digits n _ (by decide), Nat.getD_digits n _ (by decide),
    show 2*i+1+1 = 2*(i+1) by omega, e, pow_succ, pow_mul, mul_comm ((10^2)^i)]
  rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)] at a
  exact a.symm

private lemma previous (n i k : ℕ) :
    (n % 100^(i+1))^k / (10*100^i) % 10 = n^k / (10*100^i) % 10 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (n^k),
    show 10*100^i*10 = 100^(i+1) by ring, ← Nat.pow_mod]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a324296_R1.H2 := by
  intro lift limit count finish n hn hbase hmod
  by_cases h5 : 5 ∣ n
  · obtain ⟨m,rfl⟩ := h5
    by_cases hm : 5 ∣ m
    · obtain ⟨z,rfl⟩ := hm
      obtain ⟨k,hk,h13,p⟩ := twenty_five_large z (by omega)
      exact ⟨k,hk,by omega,by simpa [← Nat.mul_assoc] using p⟩
    · exact five_large m (by omega) (fun e => hm (Nat.dvd_of_mod_eq_zero e))
  by_contra! miss
  have nohit (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 16) := miss k hk hk'
  let F := fun (i r : ℕ) =>
    if 5 ∣ r then (∅ : Finset ℕ) else
    (Finset.range 100).filter (fun t =>
      t % 10 ≠ r / (10*100^i) % 10 ∧ t % 11 ≠ 0 ∧
      ∀ k ∈ Finset.Icc 2 16,
        let z := (r^k / 100^(i+1) + k*r^(k-1)*t) % 100
        z % 11 ≠ 0 ∧ z % 10 ≠ r^k / (10*100^i) % 10)
  have few : ∀ i r, (F i r).card ≤ 77 := by
    intro i r
    dsimp only [F]
    split
    · simp
    · next hr =>
        refine le_trans (Finset.card_le_card ?_) (limit r (r^2 / 100^(i+1))
          (r / (10*100^i) % 10) hr (Nat.mod_lt _ (by decide)))
        intro t ht
        obtain ⟨ht,h0,h1,h2⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨ht,h0,h1,by
          simpa only [show (2:ℕ)-1=1 by decide, pow_one] using
            (h2 2 (Finset.mem_Icc.mpr ⟨le_rfl,by decide⟩)).1⟩
  let j := Nat.log 100 (n / 10)
  have low : 10*100^j ≤ n := by
    rw [mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 10)]
    exact Nat.pow_log_le_self 100 (by omega)
  have high : n / 100^(j+1) < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 100) (n/10))
  have keep (i : ℕ) (hi : i < j) :
      n / 100^(i+1) % 100 ∈ F i (n % 100^(i+1)) := by
    have enough : 10*100^(i+1) ≤ n :=
      le_trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide) hi)) low
    have valid (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 16) :=
      block (n^k) i (enough.trans (Nat.le_self_pow (by omega) n)) (nohit k hk hk')
    have nh : ¬ 5 ∣ n % 100^(i+1) := by
      rw [Nat.dvd_mod_iff (dvd_pow (by decide : 5 ∣ 100) (by omega : i+1 ≠ 0))]
      exact h5
    dsimp only [F]
    rw [if_neg nh]
    obtain ⟨ok,adj⟩ := block n i enough hbase
    have b := previous n i 1
    simp only [pow_one] at b
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      by rwa [b],ok,?_⟩
    intro k hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
    have pow := lift n (2*(i+1)) k (by omega) (by omega)
    dsimp only at pow ⊢
    rw [pow_mul, show (10:ℕ)^2 = 100 by decide] at pow
    rw [← pow, previous]
    exact valid k (by omega) hk2
  let S := (Finset.range (100^(j+1))).filter (fun n => ¬ 5 ∣ n ∧ ∀ i ∈ Finset.range j,
      n / 100^(i+1) % 100 ∈ F i (n % 100^(i+1)))
  have mem : n % 100^(j+1) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_,?_⟩
    · rwa [Nat.dvd_mod_iff (dvd_pow (by decide : 5 ∣ 100) (by omega : j+1 ≠ 0))]
    intro i hi
    have lt := Finset.mem_range.mp hi
    have dv : 100^(i+1) * 100 ∣ (100:ℕ)^(j+1) := by
      rw [← pow_succ]; exact pow_dvd_pow _ (by omega)
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dv,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_trans (dvd_mul_right _ _) dv)]
    exact keep i lt
  have endmem : n % 100^(j+1) ∈ (S.sort (· ≤ ·)).take (80 * 77^j) := by
    rw [List.take_of_length_le (by rw [Finset.length_sort]; exact count F few j)]
    exact (Finset.mem_sort _).mpr mem
  have h := finish j _ endmem _ high
  dsimp only at h
  rw [Nat.mod_add_div] at h
  obtain ⟨k,hk,hk',p⟩ := h hn low hbase hmod
  exact nohit k (by omega) hk' p

end OMA.R_oeis_a324296_R1_H2_R1
