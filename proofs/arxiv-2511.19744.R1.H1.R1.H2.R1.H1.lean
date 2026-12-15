import OMAReductions.R_arxiv_2511_19744_R1_H1_R1_H2_R1
import Mathlib

namespace Toda55Cert

open OMA.S_arxiv_2511_19744

/-- Two distinct Toda primes. -/
abbrev Good (n : ℕ) : Prop := ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

/-- Every multiple of m in the bounded range has two Toda primes. -/
abbrev Cov (m : ℕ) : Prop := ∀ n : ℕ, 0 < n → m ∣ n → n ≤ 10 ^ 60 → Good n

/-- A certificate node: a list S of candidate primes for the node m. Each child obtained by
adjoining all but one of them either exceeds the bound or is itself a node. -/
abbrev NodeOK (keys P : List ℕ) (e : ℕ × List ℕ) : Prop :=
  2 ≤ e.2.length ∧ e.2.Nodup ∧
  (∀ c ∈ e.2, c ∈ P ∧ c % 2 = 1 ∧ (4 * e.1) % (c - 1) = 0 ∧
    (4 * e.1 / (c - 1)) % c ≠ 0 ∧ e.1 % c ≠ 0) ∧
  (∀ c ∈ e.2, 10 ^ 60 < e.1 * (e.2.erase c).prod ∨ e.1 * (e.2.erase c).prod ∈ keys)

theorem toda_of {m n c : ℕ} (hmn : m ∣ n) (hc : c.Prime) (hodd : c % 2 = 1)
    (hd : (4 * m) % (c - 1) = 0) (hnd : (4 * m / (c - 1)) % c ≠ 0) (hcn : ¬ c ∣ n) :
    IsTodaPrime n c := by
  obtain ⟨k, rfl⟩ := hmn
  have hc1 : 0 < c - 1 := by have := hc.two_le; omega
  obtain ⟨t, ht⟩ : (c - 1) ∣ 4 * m := Nat.dvd_of_mod_eq_zero hd
  have e0 : 4 * (m * k) = (c - 1) * (t * k) := by
    rw [show (c - 1) * (t * k) = ((c - 1) * t) * k by ring, ← ht]; ring
  refine ⟨hc, Nat.odd_iff.mpr hodd, ⟨t * k, e0⟩, ?_⟩
  have e1 : 4 * (m * k) / (c - 1) = t * k := by
    rw [e0]; exact Nat.mul_div_cancel_left _ hc1
  have e2 : 4 * m / (c - 1) = t := by
    rw [ht]; exact Nat.mul_div_cancel_left _ hc1
  rw [e1]
  have hct : ¬ c ∣ t := by
    intro h; apply hnd; rw [e2]; exact Nat.mod_eq_zero_of_dvd h
  have hck : ¬ c ∣ k := fun h => hcn (Dvd.dvd.mul_left h m)
  exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hc).2 hct)
    ((Nat.Prime.coprime_iff_not_dvd hc).2 hck)

theorem not_dvd_prod (a : ℕ) (ha : a.Prime) (L : List ℕ) (hL : ∀ b ∈ L, b.Prime)
    (haL : a ∉ L) : ¬ a ∣ L.prod := by
  induction L with
  | nil => simpa using ha.not_dvd_one
  | cons b L ih =>
    intro h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul ha).1 h with h1 | h1
    · have hb := (Nat.prime_dvd_prime_iff_eq ha (hL b (by simp))).1 h1
      exact haL (by simp [hb])
    · exact ih (fun x hx => hL x (by simp [hx])) (fun hx => haL (by simp [hx])) h1

theorem prod_dvd (m n : ℕ) (L : List ℕ) (hL : L.Nodup) (hp : ∀ c ∈ L, c.Prime)
    (hm : ∀ c ∈ L, ¬ c ∣ m) (hd : ∀ c ∈ L, c ∣ n) (hmn : m ∣ n) : m * L.prod ∣ n := by
  induction L with
  | nil => simpa using hmn
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    have ih' := ih hL.2 (fun c hc => hp c (by simp [hc])) (fun c hc => hm c (by simp [hc]))
      (fun c hc => hd c (by simp [hc]))
    have ha := hp a (by simp)
    have hcop : Nat.Coprime (m * L.prod) a := by
      apply Nat.Coprime.symm
      apply Nat.Coprime.mul_right
      · exact (Nat.Prime.coprime_iff_not_dvd ha).2 (hm a (by simp))
      · exact (Nat.Prime.coprime_iff_not_dvd ha).2
          (not_dvd_prod a ha L (fun c hc => hp c (by simp [hc])) hL.1)
    rw [List.prod_cons, show m * (a * L.prod) = m * L.prod * a by ring]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ih' (hd a (by simp))

theorem two_le_prod (L : List ℕ) (hL : ∀ b ∈ L, 2 ≤ b) (hne : L ≠ []) : 2 ≤ L.prod := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a L ih =>
    rw [List.prod_cons]
    have ha := hL a (by simp)
    rcases L with _ | ⟨b, L⟩
    · simpa using ha
    · have h1 := ih (fun x hx => hL x (by simp [hx])) (by simp)
      nlinarith

theorem sound (cert : List (ℕ × List ℕ)) (P : List ℕ) (hP : ∀ c ∈ P, c.Prime)
    (h : ∀ e ∈ cert, NodeOK (cert.map Prod.fst) P e) :
    ∀ k : ℕ, ∀ e ∈ cert, 10 ^ 60 - e.1 < k → Cov e.1 := by
  intro k
  induction k with
  | zero => intro e _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro e he hk n hn hmn hle
    obtain ⟨hlen, hnd, hval, hch⟩ := h e he
    have todaV : ∀ c ∈ e.2, ¬ c ∣ n → IsTodaPrime n c := by
      intro c hc hcn
      obtain ⟨hcP, hodd, hdv, hndv, _⟩ := hval c hc
      exact toda_of hmn (hP c hcP) hodd hdv hndv hcn
    by_contra hng
    have key : ∃ c ∈ e.2, ∀ d ∈ e.2, d ≠ c → d ∣ n := by
      by_cases hall : ∀ d ∈ e.2, d ∣ n
      · obtain ⟨c, hc⟩ : ∃ c, c ∈ e.2 := List.exists_mem_of_length_pos (by omega)
        exact ⟨c, hc, fun d hd _ => hall d hd⟩
      · push_neg at hall
        obtain ⟨c, hc, hcn⟩ := hall
        refine ⟨c, hc, fun d hd hdc => ?_⟩
        by_contra hdn
        exact hng ⟨d, c, hdc, todaV d hd hdn, todaV c hc hcn⟩
    obtain ⟨c, hc, hdiv⟩ := key
    have hmem : ∀ d, d ∈ e.2.erase c ↔ d ≠ c ∧ d ∈ e.2 := fun d => List.Nodup.mem_erase_iff hnd
    have hcd : e.1 * (e.2.erase c).prod ∣ n := by
      apply prod_dvd e.1 n (e.2.erase c) (hnd.erase c)
      · intro d hd; exact hP d ((hval d ((hmem d).1 hd).2).1)
      · intro d hd hdm
        exact (hval d ((hmem d).1 hd).2).2.2.2.2 (Nat.mod_eq_zero_of_dvd hdm)
      · intro d hd; exact hdiv d ((hmem d).1 hd).2 ((hmem d).1 hd).1
      · exact hmn
    have hcn := Nat.le_of_dvd hn hcd
    rcases hch c hc with hbig | hin
    · exact absurd (lt_of_lt_of_le hbig hcn) (not_lt.2 hle)
    · obtain ⟨e', he', hm'⟩ := List.mem_map.1 hin
      have hpos : 0 < e.1 := Nat.pos_of_dvd_of_pos hmn hn
      have hne : e.2.erase c ≠ [] := by
        intro h0
        have hl := List.length_erase_of_mem hc
        rw [h0] at hl
        simp at hl
        omega
      have h2 : 2 ≤ (e.2.erase c).prod :=
        two_le_prod _ (fun d hd => (hP d ((hval d ((hmem d).1 hd).2).1)).two_le) hne
      have hlt : e.1 < e'.1 := by rw [hm']; nlinarith
      have hle' : e'.1 ≤ 10 ^ 60 := by rw [hm']; exact le_trans hcn hle
      refine hng (ih e' he' ?_ n hn (by rw [hm']; exact hcd) hle)
      generalize (10 : ℕ) ^ 60 = L at *
      omega

theorem cov55 : Cov 55 := by
  have hP : ∀ c ∈ ([3, 7, 13, 23, 29, 31, 43, 47, 53, 61, 67, 71, 79, 131, 139, 157, 211, 269, 277, 283, 311, 331, 367, 373, 421, 461, 463, 547, 599, 661, 683, 691, 733, 859, 911, 941, 967, 1013, 1093, 1303, 1381, 2027, 2069, 2531, 2767, 3037, 4139, 5171, 6079, 7591, 9221, 10343, 12157, 13831, 18443, 20261, 41381, 86573, 89189] : List ℕ), c.Prime := by
    simp only [List.forall_mem_cons]
    norm_num
  have h : ∀ e ∈ ([(55, [3, 23]), (165, [7, 13, 23, 31, 61, 67, 331, 661]), (1265, [3, 47, 461, 1013, 2531]), (83295206445, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 941, 1381, 2027, 2069, 2531, 2767, 3037, 5171, 6079, 7591]), (208114676715, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 941, 1013, 1381, 2069, 2767, 3037, 5171, 7591, 9221]), (457310558595, [7, 13, 31, 61, 67, 139, 277, 283, 331, 461, 661, 691, 941, 1381, 2027, 2069, 3037, 5171, 6079, 7591]), (4485535478985, [7, 13, 31, 47, 61, 67, 139, 277, 331, 661, 691, 1381, 2027, 2767, 3037, 6079, 7591, 9221, 12157, 13831]), (14482632078915, [29, 43, 47, 53, 71, 79, 131, 139, 157, 211, 269, 277, 311, 367, 373, 421, 461, 463, 547, 599, 661, 683]), (28921509982365, [29, 43, 47, 53, 71, 79, 131, 139, 157, 211, 269, 277, 311, 331, 367, 373, 421, 461, 463, 547, 599, 683]), (70273389170765, [3, 941, 2027, 2069, 5171, 9221, 20261]), (142880892599445, [29, 43, 47, 53, 67, 71, 79, 131, 139, 157, 211, 277, 311, 367, 373, 421, 461, 463, 547, 599, 683, 691]), (156934750887915, [29, 43, 47, 53, 61, 71, 79, 131, 139, 157, 211, 269, 277, 311, 373, 421, 461, 463, 547, 599, 683, 691]), (308807090456865, [29, 31, 43, 47, 53, 71, 79, 131, 139, 157, 211, 269, 277, 367, 421, 461, 463, 547, 599, 691, 733, 859]), (416218252354905, [23, 29, 43, 53, 71, 79, 131, 157, 211, 269, 311, 367, 373, 421, 463, 547, 683, 733, 859, 911, 1093]), (736386138781755, [13, 29, 43, 47, 71, 139, 211, 269, 277, 311, 367, 373, 421, 461, 463, 683, 691, 733, 967, 1013, 1303]), (1367574257737545, [7, 47, 53, 79, 131, 139, 157, 269, 277, 311, 367, 373, 461, 599, 683, 691, 733, 859, 1013, 1381]), (39670582427351036437150446613635, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037]), (87166865910482523506464071016035, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037]), (155437182471583707068865828435285, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037]), (388480266099835354883086128003315, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2069, 2767]), (396529684539003132339963097601805, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2027, 2767]), (854161180191880286135074600253835, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 941, 1381, 2767]), (267921890186853116417701732946286245, [3, 4139, 10343, 18443, 41381, 86573, 89189]), (2273455298333416357156254827609779902514622632010010279105, [7, 13, 31, 61]), (2342152918381701817869419008463246736573489170137812098265, [7, 13, 31, 61]), (4900007360940022509809072081865799756539877671548314607745, [7, 13, 31, 61]), (10994263655753352029410031546911492692369824753366632694415, [7, 13, 31]), (19604293203428315912057353941766282483358472196300957824915, [7, 13, 31]), (48989418845870758994541969514300231873731983069905969263855, [7, 13, 31])] : List (ℕ × List ℕ)),
      NodeOK (([(55, [3, 23]), (165, [7, 13, 23, 31, 61, 67, 331, 661]), (1265, [3, 47, 461, 1013, 2531]), (83295206445, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 941, 1381, 2027, 2069, 2531, 2767, 3037, 5171, 6079, 7591]), (208114676715, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 941, 1013, 1381, 2069, 2767, 3037, 5171, 7591, 9221]), (457310558595, [7, 13, 31, 61, 67, 139, 277, 283, 331, 461, 661, 691, 941, 1381, 2027, 2069, 3037, 5171, 6079, 7591]), (4485535478985, [7, 13, 31, 47, 61, 67, 139, 277, 331, 661, 691, 1381, 2027, 2767, 3037, 6079, 7591, 9221, 12157, 13831]), (14482632078915, [29, 43, 47, 53, 71, 79, 131, 139, 157, 211, 269, 277, 311, 367, 373, 421, 461, 463, 547, 599, 661, 683]), (28921509982365, [29, 43, 47, 53, 71, 79, 131, 139, 157, 211, 269, 277, 311, 331, 367, 373, 421, 461, 463, 547, 599, 683]), (70273389170765, [3, 941, 2027, 2069, 5171, 9221, 20261]), (142880892599445, [29, 43, 47, 53, 67, 71, 79, 131, 139, 157, 211, 277, 311, 367, 373, 421, 461, 463, 547, 599, 683, 691]), (156934750887915, [29, 43, 47, 53, 61, 71, 79, 131, 139, 157, 211, 269, 277, 311, 373, 421, 461, 463, 547, 599, 683, 691]), (308807090456865, [29, 31, 43, 47, 53, 71, 79, 131, 139, 157, 211, 269, 277, 367, 421, 461, 463, 547, 599, 691, 733, 859]), (416218252354905, [23, 29, 43, 53, 71, 79, 131, 157, 211, 269, 311, 367, 373, 421, 463, 547, 683, 733, 859, 911, 1093]), (736386138781755, [13, 29, 43, 47, 71, 139, 211, 269, 277, 311, 367, 373, 421, 461, 463, 683, 691, 733, 967, 1013, 1303]), (1367574257737545, [7, 47, 53, 79, 131, 139, 157, 269, 277, 311, 367, 373, 461, 599, 683, 691, 733, 859, 1013, 1381]), (39670582427351036437150446613635, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037]), (87166865910482523506464071016035, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037]), (155437182471583707068865828435285, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037]), (388480266099835354883086128003315, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2069, 2767]), (396529684539003132339963097601805, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2027, 2767]), (854161180191880286135074600253835, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 941, 1381, 2767]), (267921890186853116417701732946286245, [3, 4139, 10343, 18443, 41381, 86573, 89189]), (2273455298333416357156254827609779902514622632010010279105, [7, 13, 31, 61]), (2342152918381701817869419008463246736573489170137812098265, [7, 13, 31, 61]), (4900007360940022509809072081865799756539877671548314607745, [7, 13, 31, 61]), (10994263655753352029410031546911492692369824753366632694415, [7, 13, 31]), (19604293203428315912057353941766282483358472196300957824915, [7, 13, 31]), (48989418845870758994541969514300231873731983069905969263855, [7, 13, 31])] : List (ℕ × List ℕ)).map Prod.fst) [3, 7, 13, 23, 29, 31, 43, 47, 53, 61, 67, 71, 79, 131, 139, 157, 211, 269, 277, 283, 311, 331, 367, 373, 421, 461, 463, 547, 599, 661, 683, 691, 733, 859, 911, 941, 967, 1013, 1093, 1303, 1381, 2027, 2069, 2531, 2767, 3037, 4139, 5171, 6079, 7591, 9221, 10343, 12157, 13831, 18443, 20261, 41381, 86573, 89189] e := by
    decide +kernel
  exact sound _ _ hP h (10 ^ 60 + 1) (55, [3, 23]) (by decide +kernel) (by norm_num)

end Toda55Cert

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1.H1 := by
  intro n hn h55 hle
  exact Toda55Cert.cov55 n hn h55 hle
