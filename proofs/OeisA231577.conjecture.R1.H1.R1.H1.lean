import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1

/-! Every listed `n` has a witness `x` with `2 ^ x + (n - x) (n - x + 1) / 2` prime. Primality comes
from one kernel-checked list of Lucas (Pratt) certificates, each of whose factors is either
certified later in the list or below `10 ^ 6` (trial division). -/

namespace OMA.A231577H1

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf 64 a (p - 1) p == 1 &&
    L.all (fun qk => pmf 64 a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

/-- Trial division for `q < 10 ^ 6`. -/
def tp (q : ℕ) : Bool :=
  1 < q && q < 1000000 && (List.range 1000).all fun d => d < 2 || q < d * d || q % d != 0

theorem tp_prime (q : ℕ) (h : tp q = true) : q.Prime := by
  simp only [tp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hq
  have hm := Nat.minFac_sq_le_self (by omega) hq
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  have h4 : q.minFac < 1000 := by nlinarith [hp.two_le]
  rcases h3 _ h4 with (h5 | h5) | h5
  · exact absurd hp.two_le (by omega)
  · nlinarith
  · exact h5 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q))

/-- `v` is small and prime by trial division, or certified in `C`. -/
def ok (C : List (ℕ × ℕ × List (ℕ × ℕ))) (v : ℕ) : Bool := tp v || C.any (·.1 == v)

/-- Certificates `(p, a, factorization of p - 1)`, factors certified further down the list. -/
def G : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (p, a, L) :: C => G C && 1 < p && chk p a L && L.all (ok C ·.1)

theorem G_prime : ∀ C, G C = true → ∀ e ∈ C, e.1.Prime
  | [], _, e, he => by simp at he
  | (p, a, L) :: C, h, e, he => by
    simp only [G, ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hC, hp⟩, hc⟩, hL⟩ := h
    rcases List.mem_cons.1 he with rfl | he
    · exact pratt p a L hc hp fun qk hq =>
        (hL qk hq).elim (tp_prime _) fun ⟨f, hf, hfe⟩ => hfe ▸ G_prime C hC f hf
    · exact G_prime C hC e he

theorem ok_prime (C : List (ℕ × ℕ × List (ℕ × ℕ))) {v : ℕ} (hG : G C = true) (h : ok C v = true) :
    v.Prime := by
  simp only [ok, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  exact h.elim (tp_prime v) fun ⟨f, hf, hfe⟩ => hfe ▸ G_prime C hG f hf

def CL : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (17179968419, 2, [(2, 1), (8589984209, 1)]),
  (8589984209, 3, [(2, 4), (13, 1), (19, 1), (29, 1), (241, 1), (311, 1)]),
  (8590030733, 2, [(2, 2), (659, 1), (3258737, 1)]),
  (3258737, 3, [(2, 4), (13, 1), (15667, 1)]),
  (9007199254826897, 3, [(2, 4), (562949953426681, 1)]),
  (562949953426681, 11, [(2, 3), (3, 1), (5, 1), (137, 1), (34242697897, 1)]),
  (34242697897, 5, [(2, 3), (3, 1), (11, 1), (23, 1), (277, 1), (20359, 1)]),
  (2194613, 2, [(2, 2), (7, 2), (11197, 1)]),
  (9007199254812623, 5, [(2, 1), (61213441, 1), (73572071, 1)]),
  (73572071, 19, [(2, 1), (5, 1), (11, 1), (13, 1), (51449, 1)]),
  (61213441, 17, [(2, 8), (3, 1), (5, 1), (19, 1), (839, 1)]),
  (562949953491437, 3, [(2, 2), (7, 1), (619, 1), (154681, 1), (209983, 1)]),
  (268512877, 2, [(2, 2), (3, 2), (137, 1), (54443, 1)]),
  (1073816129, 3, [(2, 6), (7, 1), (11, 1), (217901, 1)]),
  (1121347, 2, [(2, 1), (3, 2), (62297, 1)]),
  (4260007, 5, [(2, 1), (3, 3), (78889, 1)]),
  (72057594037977391, 7, [(2, 1), (3, 1), (5, 1), (47, 1), (233, 1), (757, 1), (5087, 1), (56957, 1)]),
  (67164809, 3, [(2, 3), (8395601, 1)]),
  (8395601, 3, [(2, 4), (5, 2), (139, 1), (151, 1)]),
  (4248919, 3, [(2, 1), (3, 2), (137, 1), (1723, 1)]),
  (2151767, 5, [(2, 1), (401, 1), (2683, 1)]),
  (33605153, 3, [(2, 5), (7, 1), (71, 1), (2113, 1)]),
  (1073785189, 6, [(2, 2), (3, 1), (7, 1), (149, 1), (85793, 1)]),
  (2140517, 2, [(2, 2), (7, 2), (67, 1), (163, 1)]),
  (8426009, 3, [(2, 3), (29, 1), (36319, 1)]),
  (1086251, 2, [(2, 1), (5, 4), (11, 1), (79, 1)]),
  (268464617, 3, [(2, 3), (7, 1), (383, 1), (12517, 1)]),
  (17179889687, 5, [(2, 1), (53, 1), (113, 1), (821, 1), (1747, 1)]),
  (4294987799, 7, [(2, 1), (22739, 1), (94441, 1)]),
  (288230376151726969, 19, [(2, 3), (3, 1), (54344881, 1), (220988597, 1)]),
  (220988597, 2, [(2, 2), (79, 1), (641, 1), (1091, 1)]),
  (54344881, 7, [(2, 4), (3, 2), (5, 1), (75479, 1)]),
  (2147499401, 3, [(2, 3), (5, 2), (73, 1), (147089, 1)]),
  (2199023265143, 5, [(2, 1), (11, 1), (99955602961, 1)]),
  (99955602961, 17, [(2, 4), (3, 1), (5, 1), (2503, 1), (166393, 1)]),
  (2107883, 2, [(2, 1), (7, 2), (137, 1), (157, 1)]),
  (4203757, 2, [(2, 2), (3, 2), (23, 1), (5077, 1)]),
  (4294971391, 6, [(2, 1), (3, 1), (5, 1), (47, 1), (3046079, 1)]),
  (3046079, 7, [(2, 1), (7, 1), (217577, 1)])]

/-- `(n, x)`: the witness `x` for each listed `n`. -/
def NX : List (ℕ × ℕ) := [(122, 32), (157, 19), (159, 22), (167, 21), (172, 19), (179, 41), (189, 19), (208, 31), (232, 58), (234, 32), (236, 34), (244, 19), (269, 28), (285, 19), (294, 20), (296, 23), (315, 21), (324, 30), (343, 25), (351, 21), (352, 22), (360, 26), (370, 56), (384, 22), (401, 20), (415, 30), (421, 28), (423, 49), (431, 53), (462, 21), (467, 53), (471, 33), (472, 19), (479, 34)]

theorem key : (G CL && NX.all fun nx => 1 ≤ nx.2 && nx.2 < nx.1 &&
    ok CL (2 ^ nx.2 + (nx.1 - nx.2) * (nx.1 - nx.2 + 1) / 2)) = true := by
  decide +kernel

end OMA.A231577H1

open OMA.A231577H1 in
theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H1_R1.H1 := by
  intro n hn
  obtain ⟨⟨_, x⟩, h, rfl⟩ := List.mem_map.1 (show n ∈ NX.map Prod.fst from hn)
  have hk := key
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk.2 _ h
  exact OMA.R_OeisA231577_conjecture_R1.pos_of _ x h1 h2 (ok_prime CL hk.1 h3)
