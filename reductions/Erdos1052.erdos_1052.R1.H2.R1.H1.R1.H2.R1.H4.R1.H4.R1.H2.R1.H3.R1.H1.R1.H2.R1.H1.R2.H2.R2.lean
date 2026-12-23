import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring



namespace E1052ForestRoots

-- Lucas-certificate adapter from Pixelstorm44's merged reduction #65921.
private theorem lucas_factors (p g : ℕ) (factors : List (ℕ × ℕ))
    (prod : p-1 = (factors.map fun x => x.1^x.2).prod)
    (full : (g : ZMod p)^(p-1) = 1)
    (cert : ∀ x ∈ factors, x.1.Prime ∧ (g : ZMod p)^((p-1)/x.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) full
  intro q hq hd
  rw [prod] at hd
  obtain ⟨r,hr,div⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨px,pow⟩ := cert x hx
  exact ((Nat.prime_dvd_prime_iff_eq hq px).mp (hq.dvd_of_dvd_pow div)).symm ▸ pow

private theorem prime_163577857 : Nat.Prime 163577857 := by
  apply lucas_factors 163577857 23 [(2,22), (3,1), (13,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by change (23 : ZMod 163577857) ^ 81788928 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (23 : ZMod 163577857) ^ 54525952 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (23 : ZMod 163577857) ^ 12582912 ≠ 1; reduce_mod_char; decide⟩

private theorem prime_81788929 : Nat.Prime 81788929 := by
  apply lucas_factors 81788929 7 [(2,21), (3,1), (13,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by change (7 : ZMod 81788929) ^ 40894464 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (7 : ZMod 81788929) ^ 27262976 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (7 : ZMod 81788929) ^ 6291456 ≠ 1; reduce_mod_char; decide⟩

private theorem prime_10410262529 : Nat.Prime 10410262529 := by
  apply lucas_factors 10410262529 3 [(2,23), (17,1), (73,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by change (3 : ZMod 10410262529) ^ 5205131264 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (3 : ZMod 10410262529) ^ 612368384 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (3 : ZMod 10410262529) ^ 142606336 ≠ 1; reduce_mod_char; decide⟩

private lemma odd_multiple_seed {q e t : ℕ} (hle : e % (2 * t) = t)
    (hcert : (257 : ZMod q) ^ t = -1) : q ∣ 1 + 257 ^ e := by
  have he : e = t * (2 * (e / (2 * t)) + 1) := by
    calc
      e = e % (2 * t) + (2 * t) * (e / (2 * t)) := (Nat.mod_add_div e (2 * t)).symm
      _ = _ := by rw [hle]; ring
  have ho : Odd (2 * (e / (2 * t)) + 1) := Nat.odd_iff.mpr (by omega)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have hval : (257 : ZMod q) ^ e = -1 := by
    conv_lhs => rw [he]
    rw [pow_mul, hcert, Odd.neg_pow ho, one_pow]
  rw [hval]
  simp

lemma new_dyadic_exclusions {e : ℕ} {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (edge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) :
    e % 2097152 ≠ 1048576 ∧ e % 4194304 ≠ 2097152 := by
  constructor
  · intro h
    have hp := seed 163577857 prime_163577857 (by decide) (by decide)
      (odd_multiple_seed (t := 1048576) h (by reduce_mod_char))
    have hq := edge 81788929 prime_81788929 (by decide) (by decide) _ hp (by decide)
    have hf := edge 47 (by norm_num) (by decide) (by decide) _ hq (by decide)
    exact (by decide : ¬3529 ≤ 47) (gap _ hf (by decide))
  · intro h
    have hp := seed 10410262529 prime_10410262529 (by decide) (by decide)
      (odd_multiple_seed (t := 2097152) h (by reduce_mod_char))
    have hf := edge 23 (by norm_num) (by decide) (by decide) _ hp (by decide)
    exact (by decide : ¬3529 ≤ 23) (gap _ hf (by decide))

end E1052ForestRoots


namespace E1052LaterRoots

-- Lucas-certificate adapter from Pixelstorm44's merged reduction #65921.
private theorem lucas_factors (p g : ℕ) (factors : List (ℕ × ℕ))
    (prod : p-1 = (factors.map fun x => x.1^x.2).prod)
    (full : (g : ZMod p)^(p-1) = 1)
    (cert : ∀ x ∈ factors, x.1.Prime ∧ (g : ZMod p)^((p-1)/x.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) full
  intro q hq hd
  rw [prod] at hd
  obtain ⟨r,hr,div⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨px,pow⟩ := cert x hx
  exact ((Nat.prime_dvd_prime_iff_eq hq px).mp (hq.dvd_of_dvd_pow div)).symm ▸ pow

private theorem prime_39582418599937 : Nat.Prime 39582418599937 := by
  apply lucas_factors 39582418599937 5 [(2,42), (3,2)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by change (5 : ZMod 39582418599937) ^ 19791209299968 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (5 : ZMod 39582418599937) ^ 13194139533312 ≠ 1; reduce_mod_char; decide⟩

private theorem prime_79164837199873 : Nat.Prime 79164837199873 := by
  apply lucas_factors 79164837199873 5 [(2,43), (3,2)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by change (5 : ZMod 79164837199873) ^ 39582418599936 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (5 : ZMod 79164837199873) ^ 26388279066624 ≠ 1; reduce_mod_char; decide⟩

private theorem prime_474989023199233 : Nat.Prime 474989023199233 := by
  apply lucas_factors 474989023199233 5 [(2,44), (3,3)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by change (5 : ZMod 474989023199233) ^ 237494511599616 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (5 : ZMod 474989023199233) ^ 158329674399744 ≠ 1; reduce_mod_char; decide⟩

private theorem prime_31525197391593473 : Nat.Prime 31525197391593473 := by
  apply lucas_factors 31525197391593473 3 [(2,52), (7,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by change (3 : ZMod 31525197391593473) ^ 15762598695796736 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (3 : ZMod 31525197391593473) ^ 4503599627370496 ≠ 1; reduce_mod_char; decide⟩

private lemma odd_multiple_seed {q e t : ℕ} (hle : e % (2 * t) = t)
    (hcert : (257 : ZMod q) ^ t = -1) : q ∣ 1 + 257 ^ e := by
  have he : e = t * (2 * (e / (2 * t)) + 1) := by
    calc
      e = e % (2 * t) + (2 * t) * (e / (2 * t)) := (Nat.mod_add_div e (2 * t)).symm
      _ = _ := by rw [hle]; ring
  have ho : Odd (2 * (e / (2 * t)) + 1) := Nat.odd_iff.mpr (by omega)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have hval : (257 : ZMod q) ^ e = -1 := by
    conv_lhs => rw [he]
    rw [pow_mul, hcert, Odd.neg_pow ho, one_pow]
  rw [hval]
  simp

lemma exclude_dyadic_level_42 {e : ℕ} {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (edge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) :
    e % 8796093022208 ≠ 4398046511104 := by
  intro h
  have h0 := seed 79164837199873 prime_79164837199873 (by decide) (by decide)
    (odd_multiple_seed (t := 4398046511104) h (by reduce_mod_char))
  have h1 := edge 39582418599937 prime_39582418599937 (by decide) (by decide) _ h0 (by decide)
  have h2 := edge 163 (by norm_num) (by decide) (by decide) _ h1 (by decide)
  exact (by decide : ¬ 3529 ≤ 163) (gap _ h2 (by decide))

lemma exclude_dyadic_level_43 {e : ℕ} {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (edge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) :
    e % 17592186044416 ≠ 8796093022208 := by
  intro h
  have h0 := seed 474989023199233 prime_474989023199233 (by decide) (by decide)
    (odd_multiple_seed (t := 8796093022208) h (by reduce_mod_char))
  have h1 := edge 101 (by norm_num) (by decide) (by decide) _ h0 (by decide)
  exact (by decide : ¬ 3529 ≤ 101) (gap _ h1 (by decide))

lemma exclude_dyadic_level_48 {e : ℕ} {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (edge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) :
    e % 562949953421312 ≠ 281474976710656 := by
  intro h
  have h0 := seed 31525197391593473 prime_31525197391593473 (by decide) (by decide)
    (odd_multiple_seed (t := 281474976710656) h (by reduce_mod_char))
  have h1 := edge 23 (by norm_num) (by decide) (by decide) _ h0 (by decide)
  exact (by decide : ¬ 3529 ≤ 23) (gap _ h1 (by decide))

end E1052LaterRoots


namespace E1052ExtraRoots

-- Lucas-certificate adapter from Pixelstorm44's merged reduction #65921.
private theorem lucas_factors (p g : ℕ) (factors : List (ℕ × ℕ))
    (prod : p-1 = (factors.map fun x => x.1^x.2).prod)
    (full : (g : ZMod p)^(p-1) = 1)
    (cert : ∀ x ∈ factors, x.1.Prime ∧ (g : ZMod p)^((p-1)/x.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) full
  intro q hq hd
  rw [prod] at hd
  obtain ⟨r,hr,div⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨px,pow⟩ := cert x hx
  exact ((Nat.prime_dvd_prime_iff_eq hq px).mp (hq.dvd_of_dvd_pow div)).symm ▸ pow

private theorem prime_133697524242821069689105416193 : Nat.Prime 133697524242821069689105416193 := by
  apply lucas_factors 133697524242821069689105416193 5 [(2,92), (3,3)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by change (5 : ZMod 133697524242821069689105416193) ^ 66848762121410534844552708096 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (5 : ZMod 133697524242821069689105416193) ^ 44565841414273689896368472064 ≠ 1; reduce_mod_char; decide⟩

private theorem prime_4892339035255822846401338933249 : Nat.Prime 4892339035255822846401338933249 := by
  apply lucas_factors 4892339035255822846401338933249 3 [(2,94), (13,1), (19,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by change (3 : ZMod 4892339035255822846401338933249) ^ 2446169517627911423200669466624 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (3 : ZMod 4892339035255822846401338933249) ^ 376333771942755603569333764096 ≠ 1; reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by change (3 : ZMod 4892339035255822846401338933249) ^ 257491528171359097179017838592 ≠ 1; reduce_mod_char; decide⟩

private lemma odd_multiple_seed {q e t : ℕ} (hle : e % (2 * t) = t)
    (hcert : (257 : ZMod q) ^ t = -1) : q ∣ 1 + 257 ^ e := by
  have he : e = t * (2 * (e / (2 * t)) + 1) := by
    calc
      e = e % (2 * t) + (2 * t) * (e / (2 * t)) := (Nat.mod_add_div e (2 * t)).symm
      _ = _ := by rw [hle]; ring
  have ho : Odd (2 * (e / (2 * t)) + 1) := Nat.odd_iff.mpr (by omega)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have hval : (257 : ZMod q) ^ e = -1 := by
    conv_lhs => rw [he]
    rw [pow_mul, hcert, Odd.neg_pow ho, one_pow]
  rw [hval]
  simp

lemma exclude_dyadic_level_91 {e : ℕ} {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (edge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) :
    e % 4951760157141521099596496896 ≠ 2475880078570760549798248448 := by
  intro h
  have h0 := seed 133697524242821069689105416193 prime_133697524242821069689105416193 (by decide) (by decide)
    (odd_multiple_seed (t := 2475880078570760549798248448) h (by reduce_mod_char))
  have h1 := edge 11 (by norm_num) (by decide) (by decide) _ h0 (by decide)
  exact (by decide : ¬ 3529 ≤ 11) (gap _ h1 (by decide))

lemma exclude_dyadic_level_93 {e : ℕ} {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (edge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) :
    e % 19807040628566084398385987584 ≠ 9903520314283042199192993792 := by
  intro h
  have h0 := seed 4892339035255822846401338933249 prime_4892339035255822846401338933249 (by decide) (by decide)
    (odd_multiple_seed (t := 9903520314283042199192993792) h (by reduce_mod_char))
  have h1 := edge 17 (by norm_num) (by decide) (by decide) _ h0 (by decide)
  exact (by decide : ¬ 3529 ≤ 17) (gap _ h1 (by decide))

end E1052ExtraRoots

namespace E1052ForestSupport

private theorem applied_level_exclusions {a e : ℕ} :
    let nodes : ℕ → Multiset ℕ := fun p =>
      Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
        if z = 2 ∨ z = 257 then {z} else {z} +
          ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
    let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
    (∀ q ∈ (((forest (2^a+1) + forest (1+257^e)).toFinset.erase 2).erase 257),
      q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) →
    e % 2^21 ≠ 2^20 ∧ e % 2^22 ≠ 2^21 ∧
    e % 2^43 ≠ 2^42 ∧ e % 2^44 ≠ 2^43 ∧ e % 2^49 ≠ 2^48 ∧
    e % 2^92 ≠ 2^91 ∧ e % 2^94 ≠ 2^93 := by
  classical
  intro nodes forest gap
  have mem_map_sum {α : Type} (l : List α) (f : α → Multiset ℕ) (q : ℕ) :
      q ∈ (l.map f).sum ↔ ∃ a ∈ l, q ∈ f a := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Multiset.mem_add, List.mem_cons, or_and_right, exists_or, eq_comm]

  have self_mem_nodes (p : ℕ) : p ∈ nodes p := by
    unfold nodes
    rw [Nat.strongRecOn_eq]
    split <;> simp

  have subtree_subset {p r : ℕ} (hp2 : p ≠ 2) (hp257 : p ≠ 257)
      (hr : r < p) (hrmem : r ∈ (p+1).primeFactorsList) : nodes r ⊆ nodes p := by
    intro q hq
    unfold nodes
    rw [Nat.strongRecOn_eq, if_neg (not_or.mpr ⟨hp2, hp257⟩)]
    apply Multiset.mem_add.mpr
    right
    change q ∈ ((p+1).primeFactorsList.map (fun s => if s < p then nodes s else 0)).sum
    apply (mem_map_sum _ _ _).mpr
    exact ⟨r, hrmem, by simpa only [if_pos hr] using hq⟩

  have nodes_edge {p q r : ℕ} (hp : p.Prime) (hq : q ∈ nodes p) (hq2 : q ≠ 2)
      (hq257 : q ≠ 257) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ q+1) : r ∈ nodes p := by
    induction p using Nat.strong_induction_on generalizing q with
    | h p ih =>
      by_cases heq : q = p
      · subst q
        have hodd := hp.odd_of_ne_two hq2
        have hodd' := hr.odd_of_ne_two hr2
        have htwo : 2 ∣ p+1 := even_iff_two_dvd.mp hodd.add_one
        have hcop : Nat.Coprime 2 r := hodd'.coprime_two_left
        have hprod := hcop.mul_dvd_of_dvd_of_dvd htwo hd
        have hbound := Nat.le_of_dvd (by omega : 0 < p+1) hprod
        exact subtree_subset hq2 hq257 (by have := hp.two_le; omega)
          ((Nat.mem_primeFactorsList_iff_dvd (by omega) hr).mpr hd) (self_mem_nodes r)
      · have tree := hq
        unfold nodes at tree
        rw [Nat.strongRecOn_eq] at tree
        split at tree
        · exact (heq (Multiset.mem_singleton.mp tree)).elim
        · rename_i hterm
          rcases Multiset.mem_add.mp tree with hs | hs
          · exact (heq (Multiset.mem_singleton.mp hs)).elim
          · change q ∈ ((p+1).primeFactorsList.map (fun s => if s < p then nodes s else 0)).sum at hs
            obtain ⟨s, hsmem, hsq⟩ := (mem_map_sum _ _ _).mp hs
            by_cases hsp : s < p
            · have hsq' : q ∈ nodes s := by simpa only [if_pos hsp] using hsq
              exact subtree_subset (not_or.mp hterm).1 (not_or.mp hterm).2 hsp hsmem
                (ih s hsp (Nat.prime_of_mem_primeFactorsList hsmem) hsq' hq2 hq257 hd)
            · simp [hsp] at hsq

  have forest_seed {x r : ℕ} (hx : x ≠ 0) (hr : r.Prime) (hd : r ∣ x) : r ∈ forest x :=
    (mem_map_sum x.primeFactorsList nodes r).mpr ⟨r, (Nat.mem_primeFactorsList_iff_dvd hx hr).mpr hd, self_mem_nodes r⟩

  have forest_edge {x q r : ℕ} (hq : q ∈ forest x) (hq2 : q ≠ 2)
      (hq257 : q ≠ 257) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ q+1) : r ∈ forest x := by
    obtain ⟨p, hpmem, hpq⟩ := (mem_map_sum x.primeFactorsList nodes q).mp hq
    exact (mem_map_sum x.primeFactorsList nodes r).mpr ⟨p, hpmem,
      nodes_edge (Nat.prime_of_mem_primeFactorsList hpmem) hpq hq2 hq257 hr hr2 hd⟩

  let B := forest (2^a+1)
  let Z := forest (1+257^e)
  let P := ((B+Z).toFinset.erase 2).erase 257
  have memP (q : ℕ) : q ∈ P ↔ q ≠ 257 ∧ q ≠ 2 ∧ (q ∈ B ∨ q ∈ Z) := by
    simp only [P, Finset.mem_erase, Multiset.mem_toFinset, Multiset.mem_add]
  have seed q (hq : Nat.Prime q) (h2 : q ≠ 2) (h257 : q ≠ 257)
      (hd : q ∣ 1+257^e) : q ∈ P :=
    (memP q).mpr ⟨h257, h2, Or.inr (forest_seed (show 1 + 257^e ≠ 0 by positivity) hq hd)⟩
  have edge q (hq : Nat.Prime q) (h2 : q ≠ 2) (h257 : q ≠ 257)
      p (hp : p ∈ P) (hd : q ∣ p+1) : q ∈ P := by
    obtain ⟨hp257, hp2, h | h⟩ := (memP p).mp hp
    · exact (memP q).mpr ⟨h257,h2, Or.inl (forest_edge h hp2 hp257 hq h2 hd)⟩
    · exact (memP q).mpr ⟨h257,h2, Or.inr (forest_edge h hp2 hp257 hq h2 hd)⟩
  obtain ⟨h20,h21⟩ := E1052ForestRoots.new_dyadic_exclusions seed edge gap
  exact ⟨h20,h21, E1052LaterRoots.exclude_dyadic_level_42 seed edge gap,
    E1052LaterRoots.exclude_dyadic_level_43 seed edge gap,
    E1052LaterRoots.exclude_dyadic_level_48 seed edge gap,
    E1052ExtraRoots.exclude_dyadic_level_91 seed edge gap,
    E1052ExtraRoots.exclude_dyadic_level_93 seed edge gap⟩


end E1052ForestSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2_H2_R2

/-!
The seven excluded dyadic valuations are 20, 21, 42, 43, 48, 91, and 93.
Each excluded valuation forces a prime divisor of the 257 seed and a forbidden
small prime along its descendant path. The original lower branch has exact
valuation 19; the higher branch must be divisible by 2^22.
-/

def H1 : Prop :=
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∃ A : ℕ, ∀ a e : ℕ, a % 16 = 8 → 24 ≤ a → 0 < e → e % 1048576 = 524288 →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 151 ≤ p) → ¬257 ∣ a →
    let B := forest (2^a+1)
    let Z := forest (1+257^e)
    let F := B + Z
    let P := (F.toFinset.erase 2).erase 257
    {3,5,7,19,31,223,991,1783,4111} ⊆ P → 607 ∉ P →
    (∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) →
    (let j := e - Z.count 257
     a = B.count 2 + Nat.log 2 (257^(B.count 257)) ∧
     257^j < 2^(Z.count 2) ∧ 2^(Z.count 2) < 2*257^j ∧
     j = B.count 257 ∧ e = Z.count 257 + Nat.log 257 (2^(Z.count 2))) →
    F = (a+1) • ({2} : Multiset ℕ) + e • ({257} : Multiset ℕ) + P.val →
    a ≤ A


def H2 : Prop :=
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∃ A : ℕ, ∀ a e : ℕ, a % 16 = 8 → 24 ≤ a → 0 < e → 4194304 ∣ e →
    (∀ v ∈ ({42,43,48,91,93} : Finset ℕ), e % 2^(v+1) ≠ 2^v) →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 151 ≤ p) → ¬257 ∣ a →
    let B := forest (2^a+1)
    let Z := forest (1+257^e)
    let F := B + Z
    let P := (F.toFinset.erase 2).erase 257
    {3,5,7,19,31,223,991,1783,4111} ⊆ P → 607 ∉ P →
    (∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) →
    (let j := e - Z.count 257
     a = B.count 2 + Nat.log 2 (257^(B.count 257)) ∧
     257^j < 2^(Z.count 2) ∧ 2^(Z.count 2) < 2*257^j ∧
     j = B.count 257 ∧ e = Z.count 257 + Nat.log 257 (2^(Z.count 2))) →
    F = (a+1) • ({2} : Multiset ℕ) + e • ({257} : Multiset ℕ) + P.val →
    a ≤ A


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro low high
  dsimp only [H1,H2] at low high
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2.H2]
  obtain ⟨L, low⟩ := low
  obtain ⟨U, high⟩ := high
  refine ⟨max L U, ?_⟩
  intro a e ha h24 he he19 hfac h257 hs h607 hgap hj hbal
  have nlo := E1052ForestSupport.applied_level_exclusions (a := a) (e := e) hgap
  obtain ⟨h20,h21,h42,h43,h48,h91,h93⟩ := nlo
  by_cases h19 : e % 1048576 = 524288
  · exact (low a e ha h24 he h19 hfac h257 hs h607 hgap hj hbal).trans (le_max_left _ _)
  · have e20 : 1048576 ∣ e := by omega
    norm_num at h20 h21
    have e22 : 4194304 ∣ e := by omega
    have hremaining : ∀ v ∈ ({42,43,48,91,93} : Finset ℕ), e % 2^(v+1) ≠ 2^v := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact (high a e ha h24 he e22 hremaining hfac h257 hs h607 hgap hj hbal).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2_H2_R2
