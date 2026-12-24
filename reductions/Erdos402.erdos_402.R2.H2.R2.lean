import OMAReductions.R_Erdos402_erdos_402_R2
import Mathlib

/-!
Graham's gcd bound for large smooth cores, reduced to two explicit statements about primes
in intervals, a finite one up to 300000000 and a density bound above it.
The elementary collision and first-moment chain is adapted from Boris Alexeev's Lean
development, formal authors Codex and GPT-5.6 Sol, after Balasubramanian and Soundararajan,
On a conjecture of R. L. Graham, Acta Arithmetica 75 (1996).
https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos402.lean
New here are the explicit constants, which replace the non-effective threshold of the source,
and the single-prime criterion for the finite range.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos402_erdos_402_R2_H2_R2

open scoped Pointwise

theorem e402c_close_aux (N α s t : ℕ) (hα : α < N) (hgap : (N - α) ^ 2 < α)
    (hle : s * t ≤ α) (hlt : s < t) (h1 : α * t < N * s) : False := by
  obtain ⟨δ, rfl⟩ : ∃ δ, N = α + δ := ⟨N - α, by omega⟩
  rw [Nat.add_sub_cancel_left] at hgap
  have hα0 : 0 < α := by
    rcases Nat.eq_zero_or_pos α with h | h
    · subst h; simp at hgap
    · exact h
  have ht0 : 0 < t := by omega
  have h6 : α * (s + 1) ≤ α * t := Nat.mul_le_mul_left α hlt
  have h7 : δ * (s + 1) ≤ δ * t := Nat.mul_le_mul_left δ hlt
  have hA : α + δ < δ * t := by nlinarith
  have hB : t * t < α + δ := by
    have h3 : α * t * t < (α + δ) * s * t := Nat.mul_lt_mul_of_pos_right h1 ht0
    have h4 : (α + δ) * s * t ≤ (α + δ) * α := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hle
    have h5 : α * (t * t) < α * (α + δ) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h5
  have hC : (α + δ) * (α + δ) < (δ * t) * (δ * t) := Nat.mul_self_lt_mul_self hA
  have hD : δ * δ ≤ α := by nlinarith
  have hE : δ * δ * (t * t) ≤ α * (t * t) := Nat.mul_le_mul_right _ hD
  have hF : α * (t * t) < α * (α + δ) := Nat.mul_lt_mul_of_pos_left hB hα0
  have hG : α * (α + δ) ≤ (α + δ) * (α + δ) := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem e402c_close (N α s t : ℕ) (hα : α < N) (hgap : (N - α) ^ 2 < α)
    (hs : s ∣ α) (ht : t ∣ α) (hco : Nat.Coprime s t)
    (h1 : α * t < N * s) (h2 : α * s < N * t) : s = 1 ∧ t = 1 := by
  have hα0 : 0 < α := by
    rcases Nat.eq_zero_or_pos α with h | h
    · subst h; simp at hgap
    · exact h
  have hle : s * t ≤ α := Nat.le_of_dvd hα0 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hco hs ht)
  have hEq : s = t := by
    rcases Nat.lt_trichotomy s t with h | h | h
    · exact (e402c_close_aux N α s t hα hgap hle h h1).elim
    · exact h
    · exact (e402c_close_aux N α t s hα hgap (by rwa [Nat.mul_comm]) h h2).elim
  subst hEq
  have h1' : s = 1 := (Nat.coprime_self s).mp hco
  exact ⟨h1', h1'⟩
theorem e402c_gcd_dvd (u v x y : ℕ) (huv : Nat.Coprime u v) (hxy : Nat.Coprime x y) :
    Nat.gcd (u * x) (v * y) ∣ Nat.gcd u y * Nat.gcd x v := by
  have h := Nat.gcd_mul_right_dvd_mul_gcd (v * y) u x
  have e1 : Nat.gcd (v * y) u = Nat.gcd u y := by
    rw [Nat.gcd_comm]
    exact Nat.Coprime.gcd_mul_left_cancel_right y huv.symm
  have e2 : Nat.gcd (v * y) x = Nat.gcd x v := by
    rw [Nat.gcd_comm]
    exact Nat.Coprime.gcd_mul_right_cancel_right v hxy.symm
  rw [e1, e2] at h
  rw [Nat.gcd_comm (u * x) (v * y)]
  exact h
theorem e402c_core (N u v x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v)
    (hu : u < N) (hv : v < N) (gu : (N - u) ^ 2 < u) (gv : (N - v) ^ 2 < v)
    (hN : N < 2 * u ∨ N < 2 * v)
    (c1 : u * x < N * Nat.gcd (u * x) (v * y)) (c2 : v * y < N * Nat.gcd (u * x) (v * y))
    (c3 : v * x < N * Nat.gcd (v * x) (u * y)) (c4 : u * y < N * Nat.gcd (v * x) (u * y)) :
    x = 1 ∧ y = 1 := by
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; simp at gu
    · exact h
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; simp at gv
    · exact h
  have hs0 : 0 < Nat.gcd u y := Nat.gcd_pos_of_pos_left y hu0
  have hs'0 : 0 < Nat.gcd v y := Nat.gcd_pos_of_pos_left y hv0
  have ht0 : 0 < Nat.gcd x v := Nat.gcd_pos_of_pos_left v hx
  have ht'0 : 0 < Nat.gcd x u := Nat.gcd_pos_of_pos_left u hx
  have hG1 : Nat.gcd (u * x) (v * y) ≤ Nat.gcd u y * Nat.gcd x v :=
    Nat.le_of_dvd (Nat.mul_pos hs0 ht0) (e402c_gcd_dvd u v x y huv hxy)
  have hG2 : Nat.gcd (v * x) (u * y) ≤ Nat.gcd v y * Nat.gcd x u :=
    Nat.le_of_dvd (Nat.mul_pos hs'0 ht'0) (e402c_gcd_dvd v u x y huv.symm hxy)
  have hcx : Nat.Coprime (Nat.gcd x v) (Nat.gcd x u) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right x v)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right x u) huv.symm)
  have hxle : Nat.gcd x v * Nat.gcd x u ≤ x :=
    Nat.le_of_dvd hx
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcx (Nat.gcd_dvd_left x v) (Nat.gcd_dvd_left x u))
  have hcy : Nat.Coprime (Nat.gcd u y) (Nat.gcd v y) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left u y)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left v y) huv)
  have hyle : Nat.gcd u y * Nat.gcd v y ≤ y :=
    Nat.le_of_dvd hy
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcy (Nat.gcd_dvd_right u y) (Nat.gcd_dvd_right v y))
  have hco1 : Nat.Coprime (Nat.gcd u y) (Nat.gcd x u) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right u y)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left x u) hxy.symm)
  have hco2 : Nat.Coprime (Nat.gcd v y) (Nat.gcd x v) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right v y)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left x v) hxy.symm)
  have hsu : Nat.gcd u y ∣ u := Nat.gcd_dvd_left u y
  have ht'u : Nat.gcd x u ∣ u := Nat.gcd_dvd_right x u
  have hs'v : Nat.gcd v y ∣ v := Nat.gcd_dvd_left v y
  have htv : Nat.gcd x v ∣ v := Nat.gcd_dvd_right x v
  generalize Nat.gcd (u * x) (v * y) = G1 at c1 c2 hG1
  generalize Nat.gcd (v * x) (u * y) = G2 at c3 c4 hG2
  generalize Nat.gcd u y = s at hG1 hyle hco1 hsu hs0 hcy
  generalize Nat.gcd x u = t' at hG2 hxle hco1 ht'u ht'0 hcx
  generalize Nat.gcd v y = s' at hG2 hyle hco2 hs'v hs'0 hcy
  generalize Nat.gcd x v = t at hG1 hxle hco2 htv ht0 hcx
  have i : u * t' < N * s := by
    have a1 : u * (t * t') ≤ u * x := Nat.mul_le_mul_left u hxle
    have a2 : N * G1 ≤ N * (s * t) := Nat.mul_le_mul_left N hG1
    have a3 : (u * t') * t < (N * s) * t :=
      calc (u * t') * t = u * (t * t') := by ring
        _ ≤ u * x := a1
        _ < N * G1 := c1
        _ ≤ N * (s * t) := a2
        _ = (N * s) * t := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  have ii' : u * s < N * t' := by
    have a1 : u * (s * s') ≤ u * y := Nat.mul_le_mul_left u hyle
    have a2 : N * G2 ≤ N * (s' * t') := Nat.mul_le_mul_left N hG2
    have a3 : (u * s) * s' < (N * t') * s' :=
      calc (u * s) * s' = u * (s * s') := by ring
        _ ≤ u * y := a1
        _ < N * G2 := c4
        _ ≤ N * (s' * t') := a2
        _ = (N * t') * s' := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  obtain ⟨hs1, ht'1⟩ := e402c_close N u s t' hu gu hsu ht'u hco1 i ii'
  have i' : v * s' < N * t := by
    have a1 : v * (s * s') ≤ v * y := Nat.mul_le_mul_left v hyle
    have a2 : N * G1 ≤ N * (s * t) := Nat.mul_le_mul_left N hG1
    have a3 : (v * s') * s < (N * t) * s :=
      calc (v * s') * s = v * (s * s') := by ring
        _ ≤ v * y := a1
        _ < N * G1 := c2
        _ ≤ N * (s * t) := a2
        _ = (N * t) * s := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  have ii : v * t < N * s' := by
    have a1 : v * (t * t') ≤ v * x := Nat.mul_le_mul_left v hxle
    have a2 : N * G2 ≤ N * (s' * t') := Nat.mul_le_mul_left N hG2
    have a3 : (v * t) * t' < (N * s') * t' :=
      calc (v * t) * t' = v * (t * t') := by ring
        _ ≤ v * x := a1
        _ < N * G2 := c3
        _ ≤ N * (s' * t') := a2
        _ = (N * s') * t' := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  obtain ⟨hs'1, ht1⟩ := e402c_close N v s' t hv gv hs'v htv hco2 ii i'
  subst hs1 ht'1 hs'1 ht1
  have hG1' : G1 ≤ 1 := by simpa using hG1
  have hG2' : G2 ≤ 1 := by simpa using hG2
  have b1 : N * G1 ≤ N * 1 := Nat.mul_le_mul_left N hG1'
  have b2 : N * G2 ≤ N * 1 := Nat.mul_le_mul_left N hG2'
  have hx2 : x < 2 := by
    by_contra h
    have h2 : 2 ≤ x := by omega
    rcases hN with hN | hN
    · have := Nat.mul_le_mul_left u h2
      omega
    · have := Nat.mul_le_mul_left v h2
      omega
  have hy2 : y < 2 := by
    by_contra h
    have h2 : 2 ≤ y := by omega
    rcases hN with hN | hN
    · have := Nat.mul_le_mul_left u h2
      omega
    · have := Nat.mul_le_mul_left v h2
      omega
  exact ⟨by omega, by omega⟩
theorem e402c_mult (N u v d d' : ℕ) (hd : 0 < d) (hd' : 0 < d') (huv : Nat.Coprime u v)
    (hu : u < N) (hv : v < N) (gu : (N - u) ^ 2 < u) (gv : (N - v) ^ 2 < v)
    (hN : N < 2 * u ∨ N < 2 * v)
    (c1 : u * d < N * Nat.gcd (u * d) (v * d')) (c2 : v * d' < N * Nat.gcd (u * d) (v * d'))
    (c3 : v * d < N * Nat.gcd (v * d) (u * d')) (c4 : u * d' < N * Nat.gcd (v * d) (u * d')) :
    d = d' := by
  obtain ⟨x, y, hxy, hdx, hdy⟩ := Nat.exists_coprime d d'
  have hg : 0 < Nat.gcd d d' := Nat.gcd_pos_of_pos_left d' hd
  generalize Nat.gcd d d' = g at hdx hdy hg
  subst hdx hdy
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hd
    · exact h
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · subst h; simp at hd'
    · exact h
  have e1 : Nat.gcd (u * (x * g)) (v * (y * g)) = Nat.gcd (u * x) (v * y) * g := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.gcd_mul_right]
  have e2 : Nat.gcd (v * (x * g)) (u * (y * g)) = Nat.gcd (v * x) (u * y) * g := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.gcd_mul_right]
  rw [e1] at c1 c2
  rw [e2] at c3 c4
  have c1' : u * x < N * Nat.gcd (u * x) (v * y) := by
    have h : (u * x) * g < (N * Nat.gcd (u * x) (v * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c1
    exact Nat.lt_of_mul_lt_mul_right h
  have c2' : v * y < N * Nat.gcd (u * x) (v * y) := by
    have h : (v * y) * g < (N * Nat.gcd (u * x) (v * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c2
    exact Nat.lt_of_mul_lt_mul_right h
  have c3' : v * x < N * Nat.gcd (v * x) (u * y) := by
    have h : (v * x) * g < (N * Nat.gcd (v * x) (u * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c3
    exact Nat.lt_of_mul_lt_mul_right h
  have c4' : u * y < N * Nat.gcd (v * x) (u * y) := by
    have h : (u * y) * g < (N * Nat.gcd (v * x) (u * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c4
    exact Nat.lt_of_mul_lt_mul_right h
  obtain ⟨rfl, rfl⟩ := e402c_core N u v x y hx hy hxy huv hu hv gu gv hN c1' c2' c3' c4'
  rfl
theorem e402c_pair (A : Finset ℕ) (h0 : 0 ∉ A)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) :
    ∃ g u v, 0 < g ∧ a = u * g ∧ b = v * g ∧ Nat.Coprime u v ∧ u < A.card ∧ v < A.card ∧
      Nat.gcd a b = g := by
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  obtain ⟨u, v, huv, hau, hbv⟩ := Nat.exists_coprime a b
  have h1 := hlt a ha b hb
  have h2 := hlt b hb a ha
  rw [Nat.gcd_comm b a] at h2
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
  refine ⟨Nat.gcd a b, u, v, hg0, hau, hbv, huv, ?_, ?_, rfl⟩
  · exact Nat.lt_of_mul_lt_mul_right (lt_of_eq_of_lt hau.symm h1)
  · exact Nat.lt_of_mul_lt_mul_right (lt_of_eq_of_lt hbv.symm h2)
theorem e402c_notdvd (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hg : A.gcd id = 1)
    (hp : p.Prime) (hNp : A.card < p)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (a : ℕ) (ha : a ∈ A) : ¬ p ∣ a := by
  intro hpa
  have hex : ∃ b ∈ A, ¬ p ∣ b := by
    by_contra hall
    have hall' : ∀ b ∈ A, p ∣ id b := by
      intro b hb
      by_contra hnb
      exact hall ⟨b, hb, hnb⟩
    have h1 : p ∣ A.gcd id := Finset.dvd_gcd hall'
    rw [hg] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  obtain ⟨b, hb, hpb⟩ := hex
  obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, -⟩ := e402c_pair A h0 hlt a b ha hb
  have hpg : ¬ p ∣ g := fun h => hpb (by rw [hbv]; exact Dvd.dvd.mul_left h v)
  rw [hau] at hpa
  have hpu : p ∣ u := (hp.dvd_mul.mp hpa).resolve_right hpg
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, Nat.zero_mul] at hau
      exact absurd (hau ▸ ha) h0
    · exact h
  have := Nat.le_of_dvd hu0 hpu
  omega
theorem e402c_sum (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hp : p.Prime) (hNp : A.card < p)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (hnd : ∀ a ∈ A, ¬ p ∣ a)
    (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hab : p ∣ a + b) :
    ∃ g u v, 0 < g ∧ a = u * g ∧ b = v * g ∧ Nat.Coprime u v ∧ u < A.card ∧ v < A.card ∧
      u + v = p ∧ Nat.gcd a b = g := by
  obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hgab⟩ := e402c_pair A h0 hlt a b ha hb
  refine ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, ?_, hgab⟩
  have hpg : ¬ p ∣ g := fun h => hnd a ha (by rw [hau]; exact Dvd.dvd.mul_left h u)
  have h1 : p ∣ (u + v) * g := by
    rw [Nat.add_mul, ← hau, ← hbv]; exact hab
  have h2 : p ∣ u + v := (hp.dvd_mul.mp h1).resolve_right hpg
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, Nat.zero_mul] at hau
      exact absurd (hau ▸ ha) h0
    · exact h
  obtain ⟨k, hk⟩ := h2
  have hk1 : k = 1 := by
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; omega
      · exact h
    by_contra hne
    have h2k : 2 ≤ k := by omega
    have := Nat.mul_le_mul_left p h2k
    omega
  subst hk1
  omega
theorem e402c_inj_le (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hp : p.Prime) (hNp : A.card < p)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (hnd : ∀ a ∈ A, ¬ p ∣ a)
    (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hba : b ≤ a) (hmod : a % p = b % p) : a = b := by
  obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, -⟩ := e402c_pair A h0 hlt a b ha hb
  have hpg : ¬ p ∣ g := fun h => hnd a ha (by rw [hau]; exact Dvd.dvd.mul_left h u)
  have h1 : p ∣ a - b := (Nat.modEq_iff_dvd' hba).mp hmod.symm
  have h2 : a - b = (u - v) * g := by rw [hau, hbv, Nat.sub_mul]
  rw [h2] at h1
  have h3 : p ∣ u - v := (hp.dvd_mul.mp h1).resolve_right hpg
  have h4 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
  have h5 : v ≤ u := by
    rw [hau, hbv] at hba
    exact Nat.le_of_mul_le_mul_right hba hg0
  have h6 : u = v := by omega
  rw [hau, hbv, h6]
theorem e402c_inj (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hp : p.Prime) (hNp : A.card < p)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (hnd : ∀ a ∈ A, ¬ p ∣ a)
    (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hmod : a % p = b % p) : a = b := by
  rcases le_total b a with h | h
  · exact e402c_inj_le A p h0 hp hNp hlt hnd a b ha hb h hmod
  · exact (e402c_inj_le A p h0 hp hNp hlt hnd b a hb ha h hmod.symm).symm
theorem e402c_main (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hg : A.gcd id = 1)
    (hp : p.Prime) (hNp : A.card < p) (hp2 : p < 2 * A.card)
    (hgap : ∀ α ∈ Finset.Icc ((p + 1) / 2) A.card,
        (A.card - α) ^ 2 < α ∧ p - α ≤ A.card ∧ (A.card - (p - α)) ^ 2 < p - α)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) : False := by
  classical
  have hnd : ∀ a ∈ A, ¬ p ∣ a := fun a ha => e402c_notdvd A p h0 hg hp hNp hlt a ha
  have hinj : ∀ a ∈ A, ∀ b ∈ A, a % p = b % p → a = b :=
    fun a ha b hb h => e402c_inj A p h0 hp hNp hlt hnd a b ha hb h
  have hmodpos : ∀ a ∈ A, 0 < a % p :=
    fun a ha => Nat.pos_of_ne_zero (fun h => hnd a ha (Nat.dvd_of_mod_eq_zero h))
  have hmodlt : ∀ a : ℕ, a % p < p := fun a => Nat.mod_lt a hp.pos
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = A.filter (fun a => ¬ ∃ b ∈ A, p ∣ a + b) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Finset ℕ, M = A.filter (fun a => ∃ b ∈ A, p ∣ a + b) := ⟨_, rfl⟩
  have hMU : M.card + U.card = A.card := by
    rw [hM, hU]; exact Finset.card_filter_add_card_filter_not _
  have hUmem : ∀ a ∈ U, a ∈ A ∧ ¬ ∃ b ∈ A, p ∣ a + b := by
    intro a ha; rw [hU] at ha; exact Finset.mem_filter.mp ha
  have hMmem : ∀ a ∈ M, a ∈ A ∧ ∃ b ∈ A, p ∣ a + b := by
    intro a ha; rw [hM] at ha; exact Finset.mem_filter.mp ha
  have hR : (A.image (fun a => a % p)).card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    have ha' : a ∈ A := ha
    have hb' : b ∈ A := hb
    exact hinj a ha' b hb' h
  have hR' : (U.image (fun a => p - a % p)).card = U.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    have ha' : a ∈ U := ha
    have hb' : b ∈ U := hb
    have h' : p - a % p = p - b % p := h
    have h1 := hmodlt a
    have h2 := hmodlt b
    have h3 : a % p = b % p := by omega
    exact hinj a (hUmem a ha').1 b (hUmem b hb').1 h3
  have hdisj : Disjoint (A.image (fun a => a % p)) (U.image (fun a => p - a % p)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hx'
    have hax' : a % p = x := hax
    have hbx' : p - b % p = x := hbx
    apply (hUmem b hb).2
    refine ⟨a, ha, ?_⟩
    have h1 := hmodlt b
    have h2 : b % p + a % p = p := by omega
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2, Nat.mod_self])
  have hsub : A.image (fun a => a % p) ∪ U.image (fun a => p - a % p) ⊆ Finset.Ico 1 p := by
    intro x hx
    rw [Finset.mem_Ico]
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
      have hax' : a % p = x := hax
      have h1 := hmodpos a ha
      have h2 := hmodlt a
      constructor <;> omega
    · obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hx
      have hbx' : p - b % p = x := hbx
      have h1 := hmodpos b (hUmem b hb).1
      have h2 := hmodlt b
      constructor <;> omega
  have hcount : A.card + U.card ≤ p - 1 := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hR, hR', Nat.card_Ico] at h
    exact h
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ),
      P = (A ×ˢ A).filter (fun ab => p ∣ ab.1 + ab.2) := ⟨_, rfl⟩
  have hPmem : ∀ ab : ℕ × ℕ, ab ∈ P ↔ (ab.1 ∈ A ∧ ab.2 ∈ A) ∧ p ∣ ab.1 + ab.2 := by
    intro ab; rw [hP, Finset.mem_filter, Finset.mem_product]
  have hMP : M.card ≤ P.card := by
    apply Finset.card_le_card_of_surjOn Prod.fst
    intro a ha
    have ha' : a ∈ M := ha
    obtain ⟨haA, b, hb, hab⟩ := hMmem a ha'
    have hmem : (a, b) ∈ P := (hPmem (a, b)).mpr ⟨⟨haA, hb⟩, hab⟩
    exact ⟨(a, b), hmem, rfl⟩
  have hdata : ∀ ab ∈ P, ∃ g u v, 0 < g ∧ ab.1 = u * g ∧ ab.2 = v * g ∧ Nat.Coprime u v ∧
      u < A.card ∧ v < A.card ∧ u + v = p ∧ ab.1 / Nat.gcd ab.1 ab.2 = u := by
    intro ab hab
    obtain ⟨⟨ha, hb⟩, hdvd⟩ := (hPmem ab).mp hab
    obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hsum, hgab⟩ :=
      e402c_sum A p h0 hp hNp hlt hnd ab.1 ab.2 ha hb hdvd
    refine ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hsum, ?_⟩
    rw [hgab]
    exact Nat.div_eq_of_eq_mul_left hg0 hau
  have hPI : P.card ≤ (Finset.Icc (p - A.card + 1) (A.card - 1)).card := by
    apply Finset.card_le_card_of_injOn (fun ab : ℕ × ℕ => ab.1 / Nat.gcd ab.1 ab.2)
    · intro ab hab
      have hab' : ab ∈ P := hab
      obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hsum, hq⟩ := hdata ab hab'
      show ab.1 / Nat.gcd ab.1 ab.2 ∈ Finset.Icc (p - A.card + 1) (A.card - 1)
      rw [hq, Finset.mem_Icc]
      omega
    · intro ab hab ab' hab' heq
      have habP : ab ∈ P := hab
      have habP' : ab' ∈ P := hab'
      have hab1 := (hPmem ab).mp habP
      have hab2 := (hPmem ab').mp habP'
      obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hsum, hq⟩ := hdata ab habP
      obtain ⟨g', u', v', hg0', hau', hbv', huv', hu', hv', hsum', hq'⟩ := hdata ab' habP'
      have heq' : u = u' := by
        have h : ab.1 / Nat.gcd ab.1 ab.2 = ab'.1 / Nat.gcd ab'.1 ab'.2 := heq
        rw [hq, hq'] at h
        exact h
      subst heq'
      have hvv : v = v' := by omega
      subst hvv
      have hgaps : (A.card - u) ^ 2 < u ∧ (A.card - v) ^ 2 < v := by
        rcases le_total v u with hvu | hvu
        · have hmem : u ∈ Finset.Icc ((p + 1) / 2) A.card := by
            rw [Finset.mem_Icc]; omega
          obtain ⟨g1, -, g2⟩ := hgap u hmem
          have hpv : p - u = v := by omega
          rw [hpv] at g2
          exact ⟨g1, g2⟩
        · have hmem : v ∈ Finset.Icc ((p + 1) / 2) A.card := by
            rw [Finset.mem_Icc]; omega
          obtain ⟨g1, -, g2⟩ := hgap v hmem
          have hpu : p - v = u := by omega
          rw [hpu] at g2
          exact ⟨g2, g1⟩
      have c1 := hlt ab.1 hab1.1.1 ab'.2 hab2.1.2
      have c2 := hlt ab'.2 hab2.1.2 ab.1 hab1.1.1
      have c3 := hlt ab.2 hab1.1.2 ab'.1 hab2.1.1
      have c4 := hlt ab'.1 hab2.1.1 ab.2 hab1.1.2
      rw [Nat.gcd_comm] at c2 c4
      rw [hau, hbv'] at c1 c2
      rw [hbv, hau'] at c3 c4
      have hgg : g = g' :=
        e402c_mult A.card u v g g' hg0 hg0' huv hu hv hgaps.1 hgaps.2 (by omega) c1 c2 c3 c4
      apply Prod.ext
      · rw [hau, hau', hgg]
      · rw [hbv, hbv', hgg]
  rw [Nat.card_Icc] at hPI
  omega
private def GrahamBound (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a

private lemma residue_inj_of_div_gcd_lt {p a b : ℕ} (hp : p.Prime)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hpa : ¬p ∣ a)
    (ha : a / a.gcd b < p) (hb : b / a.gcd b < p)
    (hc : (a : ZMod p) = (b : ZMod p)) : a = b := by
  letI : Fact p.Prime := ⟨hp⟩
  let g := a.gcd b
  let x := a / g
  let y := b / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  have hxlt : x < p := ha
  have hylt : y < p := hb
  have hga : g * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgb : g * y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hpg : ¬p ∣ g := fun h ↦ hpa (h.trans (Nat.gcd_dvd_left a b))
  have hcg0 : (g : ZMod p) ≠ 0 := by
    intro hz
    exact hpg ((ZMod.natCast_eq_zero_iff g p).mp hz)
  have hc' : (g : ZMod p) * x = (g : ZMod p) * y := by
    calc
      (g : ZMod p) * x = ((g * x : ℕ) : ZMod p) := (Nat.cast_mul g x).symm
      _ = (a : ZMod p) := congrArg (fun n : ℕ ↦ (n : ZMod p)) hga
      _ = (b : ZMod p) := hc
      _ = ((g * y : ℕ) : ZMod p) := congrArg (fun n : ℕ ↦ (n : ZMod p)) hgb.symm
      _ = (g : ZMod p) * y := Nat.cast_mul g y
  have hxyZ : (x : ZMod p) = y := mul_left_cancel₀ hcg0 hc'
  have hxy : x = y := by
    have hv := congrArg ZMod.val hxyZ
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] using hv
  rw [← hga, ← hgb, hxy]

private def foldedResidue (p a : ℕ) : ℕ :=
  min (a % p) (p - a % p)

private lemma foldedResidue_pos {p a : ℕ} (hp : 0 < p) (hpa : ¬p ∣ a) :
    0 < foldedResidue p a := by
  have hrlt : a % p < p := Nat.mod_lt a hp
  have hr0 : a % p ≠ 0 := by
    intro h
    exact hpa (Nat.dvd_of_mod_eq_zero h)
  unfold foldedResidue
  omega

private lemma foldedResidue_le_div_two {p a : ℕ} (hp : 0 < p) :
    foldedResidue p a ≤ p / 2 := by
  have hrlt : a % p < p := Nat.mod_lt a hp
  unfold foldedResidue
  omega

private lemma foldedResidue_eq_iff {p a b : ℕ} (hp : 0 < p)
    (hpa : ¬p ∣ a) (hpb : ¬p ∣ b)
    (h : foldedResidue p a = foldedResidue p b) :
    a % p = b % p ∨ a % p + b % p = p := by
  have halt : a % p < p := Nat.mod_lt a hp
  have hblt : b % p < p := Nat.mod_lt b hp
  have ha0 : a % p ≠ 0 := fun hz ↦ hpa (Nat.dvd_of_mod_eq_zero hz)
  have hb0 : b % p ≠ 0 := fun hz ↦ hpb (Nat.dvd_of_mod_eq_zero hz)
  unfold foldedResidue at h
  simp only [min_def] at h
  split at h <;> split at h <;> omega

private noncomputable def foldedMin (A : Finset ℕ) (p a : ℕ) : ℕ := by
  classical
  exact if ha : a ∈ A then
    (A.filter fun b ↦ foldedResidue p b = foldedResidue p a).min'
      ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  else 0

private lemma foldedMin_mem {A : Finset ℕ} {p a : ℕ} (ha : a ∈ A) :
    foldedMin A p a ∈ A := by
  classical
  unfold foldedMin
  rw [dif_pos ha]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private lemma foldedMin_color {A : Finset ℕ} {p a : ℕ} (ha : a ∈ A) :
    foldedResidue p (foldedMin A p a) = foldedResidue p a := by
  classical
  unfold foldedMin
  rw [dif_pos ha]
  let S := A.filter fun b ↦ foldedResidue p b = foldedResidue p a
  have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  exact (Finset.mem_filter.mp (S.min'_mem hS)).2

private lemma foldedMin_le {A : Finset ℕ} {p a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hcolor : foldedResidue p b = foldedResidue p a) : foldedMin A p a ≤ b := by
  classical
  unfold foldedMin
  rw [dif_pos ha]
  apply Finset.min'_le
  exact Finset.mem_filter.mpr ⟨hb, hcolor⟩

private lemma foldedMin_eq_of_color {A : Finset ℕ} {p a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A)
    (hcolor : foldedResidue p a = foldedResidue p b) :
    foldedMin A p a = foldedMin A p b := by
  apply Nat.le_antisymm
  · apply foldedMin_le ha (foldedMin_mem hb)
    exact (foldedMin_color hb).trans hcolor.symm
  · apply foldedMin_le hb (foldedMin_mem ha)
    exact (foldedMin_color ha).trans hcolor

private def representedMultipliers (A : Finset ℕ) (α β : ℕ) : Finset ℕ :=
  (A.image fun a ↦ a / α).filter fun d ↦ 0 < d ∧ α * d ∈ A ∧ β * d ∈ A

private lemma mem_representedMultipliers {A : Finset ℕ} {α β d : ℕ} (hα : 0 < α) :
    d ∈ representedMultipliers A α β ↔ 0 < d ∧ α * d ∈ A ∧ β * d ∈ A := by
  classical
  constructor
  · exact fun h ↦ (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨α * d, h.2.1, ?_⟩, h⟩
    exact Nat.mul_div_cancel_left d hα

private lemma representedMultipliers_nonzero {A : Finset ℕ} {α β : ℕ} (hα : 0 < α) :
    0 ∉ representedMultipliers A α β := by
  rw [mem_representedMultipliers hα]
  simp

private def representationCount (A : Finset ℕ) (p α : ℕ) : ℕ :=
  (representedMultipliers A α (p - α)).card

private def representationPairs (A : Finset ℕ) (p : ℕ) :
    Finset ((α : ℕ) × ℕ) :=
  (Finset.Icc ((p + 1) / 2) A.card).sigma fun α ↦
    representedMultipliers A α (p - α)

private lemma zero_card_le_excess {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (h : S.card ≤ S.sum f) :
    (S.filter fun x ↦ f x = 0).card ≤
      (S.filter fun x ↦ 2 ≤ f x).sum fun x ↦ f x - 1 := by
  let Z := S.filter fun x ↦ f x = 0
  let M := S.filter fun x ↦ 2 ≤ f x
  have hZ : Z.card = ∑ x ∈ S, if f x = 0 then 1 else 0 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_filter (fun x ↦ f x = 0) (fun _ ↦ 1)
  have hM : M.sum (fun x ↦ f x - 1) =
      ∑ x ∈ S, if 2 ≤ f x then f x - 1 else 0 := by
    exact Finset.sum_filter (fun x ↦ 2 ≤ f x) (fun x ↦ f x - 1)
  have hid : S.sum f + Z.card = S.card + M.sum (fun x ↦ f x - 1) := by
    rw [hZ, hM, Finset.card_eq_sum_ones]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> omega
  change Z.card ≤ M.sum fun x ↦ f x - 1
  omega

private def normalize (A : Finset ℕ) : Finset ℕ :=
  A.image fun a ↦ a / A.gcd id

private lemma gcd_pos (A : Finset ℕ) (h₀ : 0 ∉ A) (hA : A.Nonempty) :
    0 < A.gcd id := by
  apply Nat.pos_of_ne_zero
  intro hg
  obtain ⟨a, ha⟩ := hA
  have := Finset.gcd_eq_zero_iff.mp hg a ha
  exact h₀ (this ▸ ha)

private lemma normalize_card (A : Finset ℕ) : (normalize A).card = A.card := by
  classical
  rw [normalize, Finset.card_image_of_injOn]
  intro a ha b hb hab
  have hda : A.gcd id ∣ a := by
    obtain ⟨c, hc⟩ := Finset.gcd_dvd (f := id) ha
    exact ⟨c, hc⟩
  have hdb : A.gcd id ∣ b := by
    obtain ⟨c, hc⟩ := Finset.gcd_dvd (f := id) hb
    exact ⟨c, hc⟩
  exact (Nat.div_left_inj hda hdb).mp hab

private lemma normalize_nonzero (A : Finset ℕ) (h₀ : 0 ∉ A) : 0 ∉ normalize A := by
  classical
  intro h
  obtain ⟨a, ha, hadiv⟩ := Finset.mem_image.mp h
  have hgda : A.gcd id ∣ a := Finset.gcd_dvd ha
  have ha0 : a ≠ 0 := fun hzero ↦ h₀ (hzero ▸ ha)
  have hdiv0 : a / A.gcd id ≠ 0 := by
    apply Nat.ne_of_gt
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hgda)
      (gcd_pos A h₀ ⟨a, ha⟩)
  exact hdiv0 hadiv

private lemma normalize_gcd (A : Finset ℕ) (h₀ : 0 ∉ A) (hA : A.Nonempty) :
    (normalize A).gcd id = 1 := by
  classical
  unfold normalize
  rw [← Finset.gcd_eq_gcd_image]
  obtain ⟨a, ha⟩ := hA
  exact Finset.gcd_div_id_eq_one ha (fun h ↦ h₀ (h ▸ ha))

private lemma div_gcd_lt_card_of_not_grahamBound (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (ha0 : a ≠ 0) : a / a.gcd b < A.card := by
  have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  rw [Nat.div_lt_iff_lt_mul hgpos]
  exact Nat.lt_of_not_ge fun h ↦ hbad ⟨a, ha, b, hb, by simpa [mul_comm] using h⟩

private lemma prime_not_dvd_of_card_le (A : Finset ℕ) (h₀ : 0 ∉ A)
    (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A) {p : ℕ} (hp : p.Prime)
    (hcard : A.card ≤ p) {a : ℕ} (ha : a ∈ A) : ¬p ∣ a := by
  intro hpa
  have hex : ∃ b ∈ A, ¬p ∣ b := by
    by_contra h
    push Not at h
    have hpgcd : p ∣ A.gcd id := Finset.dvd_gcd fun b hb ↦ h b hb
    rw [hgcd] at hpgcd
    exact hp.not_dvd_one hpgcd
  obtain ⟨b, hb, hpb⟩ := hex
  have ha0 : a ≠ 0 := fun hz ↦ h₀ (hz ▸ ha)
  have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  have hpg : ¬p ∣ a.gcd b := fun h ↦ hpb (h.trans (Nat.gcd_dvd_right a b))
  have hpquot : p ∣ a / a.gcd b := by
    have hprod : (a / a.gcd b) * a.gcd b = a :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have hp_prod : p ∣ (a / a.gcd b) * a.gcd b := by
      rw [hprod]
      exact hpa
    exact (hp.dvd_mul.mp hp_prod).resolve_right hpg
  have hqpos : 0 < a / a.gcd b :=
    Nat.div_pos (Nat.gcd_le_left b (Nat.pos_of_ne_zero ha0)) hgpos
  have hple : p ≤ a / a.gcd b := Nat.le_of_dvd hqpos hpquot
  have hlt := div_gcd_lt_card_of_not_grahamBound A hbad ha hb ha0
  omega

private lemma prime_not_dvd_of_card_le_two_mul (A : Finset ℕ) (h₀ : 0 ∉ A)
    (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A) {q : ℕ} (hq : q.Prime)
    (hlarge : A.card ≤ 2 * q) {a : ℕ} (ha : a ∈ A) : ¬q ∣ a := by
  classical
  by_cases hcard : A.card ≤ q
  · exact prime_not_dvd_of_card_le A h₀ hgcd hbad hq hcard ha
  have hqn : q < A.card := Nat.lt_of_not_ge hcard
  intro hqa
  let C := A.filter fun x ↦ q ∣ x
  let V := A.filter fun x ↦ ¬q ∣ x
  let U := C.image fun x ↦ x / q
  have hCne : C.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hqa⟩⟩
  have hVne : V.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall : ∀ x ∈ A, q ∣ x := by
      intro x hx
      by_contra hqx
      have : x ∈ V := Finset.mem_filter.mpr ⟨hx, hqx⟩
      simpa [h] using this
    have hqgcd : q ∣ A.gcd id := Finset.dvd_gcd hall
    rw [hgcd] at hqgcd
    exact hq.not_dvd_one hqgcd
  have hUne : U.Nonempty := hCne.image _
  have hUcard : U.card = C.card := by
    dsimp only [U]
    rw [Finset.card_image_of_injOn]
    intro x hx y hy hxy
    have hqx : q ∣ x := (Finset.mem_filter.mp hx).2
    have hqy : q ∣ y := (Finset.mem_filter.mp hy).2
    exact (Nat.div_left_inj hqx hqy).mp hxy
  have hpartition : C.card + V.card = A.card := by
    simpa only [C, V] using
      (Finset.card_filter_add_card_filter_not (s := A) (p := fun x ↦ q ∣ x))
  have hcross : ∀ c ∈ C, ∀ v ∈ V, c / q ∣ v := by
    intro c hc v hv
    have hcA : c ∈ A := (Finset.mem_filter.mp hc).1
    have hqc : q ∣ c := (Finset.mem_filter.mp hc).2
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hqv : ¬q ∣ v := (Finset.mem_filter.mp hv).2
    have hc0 : c ≠ 0 := fun hz ↦ h₀ (hz ▸ hcA)
    have hgpos : 0 < c.gcd v := Nat.gcd_pos_of_pos_left v (Nat.pos_of_ne_zero hc0)
    have hqg : ¬q ∣ c.gcd v := fun h ↦ hqv (h.trans (Nat.gcd_dvd_right c v))
    have hqquot : q ∣ c / c.gcd v := by
      have hprod : (c / c.gcd v) * c.gcd v = c :=
        Nat.div_mul_cancel (Nat.gcd_dvd_left c v)
      have : q ∣ (c / c.gcd v) * c.gcd v := by simpa [hprod] using hqc
      exact (hq.dvd_mul.mp this).resolve_right hqg
    have hquotpos : 0 < c / c.gcd v :=
      Nat.div_pos (Nat.gcd_le_left v (Nat.pos_of_ne_zero hc0)) hgpos
    have hquotlt : c / c.gcd v < A.card :=
      div_gcd_lt_card_of_not_grahamBound A hbad hcA hvA hc0
    have hquoteq : c / c.gcd v = q := by
      obtain ⟨k, hk⟩ := hqquot
      have hkpos : 0 < k := by
        exact Nat.pos_of_mul_pos_left (hk ▸ hquotpos)
      have hkle : k = 1 := by
        by_contra hk1
        have hk2 : 2 ≤ k := by omega
        have htwo : 2 * q ≤ c / c.gcd v := by
          calc
            2 * q = q * 2 := Nat.mul_comm 2 q
            _ ≤ q * k := Nat.mul_le_mul_left q hk2
            _ = c / c.gcd v := hk.symm
        omega
      simpa [hkle] using hk
    have hcprod : q * (c / q) = c := by
      simpa [mul_comm] using Nat.mul_div_cancel' hqc
    have hgprod : q * c.gcd v = c := by
      calc
        q * c.gcd v = (c / c.gcd v) * c.gcd v := by rw [hquoteq]
        _ = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c v)
    have hg : c.gcd v = c / q := Nat.mul_left_cancel hq.pos (hgprod.trans hcprod.symm)
    rw [← hg]
    exact Nat.gcd_dvd_right c v
  have hcrossU : ∀ u ∈ U, ∀ v ∈ V, u ∣ v := by
    intro u hu v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
    exact hcross c hc v hv
  let u₀ := U.min' hUne
  let v₀ := V.min' hVne
  have hu₀ : u₀ ∈ U := U.min'_mem hUne
  have hv₀ : v₀ ∈ V := V.min'_mem hVne
  have hu₀pos : 0 < u₀ := by
    obtain ⟨c, hc, hcu⟩ := Finset.mem_image.mp hu₀
    have hcA : c ∈ A := (Finset.mem_filter.mp hc).1
    have hc0 : c ≠ 0 := fun h ↦ h₀ (h ▸ hcA)
    have hqc : q ∣ c := (Finset.mem_filter.mp hc).2
    rw [← hcu]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hqc) hq.pos
  have hv₀pos : 0 < v₀ := by
    exact Nat.pos_of_ne_zero fun h ↦ h₀ (h ▸ (Finset.mem_filter.mp hv₀).1)
  let S₁ := U.image fun u ↦ v₀ / u
  let S₂ := (V.erase v₀).image fun v ↦ v / u₀
  have hS₁card : S₁.card = U.card := by
    dsimp only [S₁]
    rw [Finset.card_image_of_injOn]
    intro u hu w hw huw
    have huv : u ∣ v₀ := hcrossU u hu v₀ hv₀
    have hwv : w ∣ v₀ := hcrossU w hw v₀ hv₀
    have hu0 : 0 < u := by
      exact Nat.pos_of_dvd_of_pos huv hv₀pos
    have hquotpos : 0 < v₀ / u := Nat.div_pos (Nat.le_of_dvd hv₀pos huv) hu0
    change v₀ / u = v₀ / w at huw
    apply Nat.mul_left_cancel hquotpos
    calc
      (v₀ / u) * u = v₀ := Nat.div_mul_cancel huv
      _ = (v₀ / w) * w := (Nat.div_mul_cancel hwv).symm
      _ = (v₀ / u) * w := congrArg (fun z ↦ z * w) huw.symm
  have hS₂card : S₂.card = V.card - 1 := by
    dsimp only [S₂]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem hv₀]
    · intro v hv w hw hvw
      have hvV : v ∈ V := Finset.mem_of_mem_erase hv
      have hwV : w ∈ V := Finset.mem_of_mem_erase hw
      have huv : u₀ ∣ v := hcrossU u₀ hu₀ v hvV
      have huw : u₀ ∣ w := hcrossU u₀ hu₀ w hwV
      change v / u₀ = w / u₀ at hvw
      calc
        v = (v / u₀) * u₀ := (Nat.div_mul_cancel huv).symm
        _ = (w / u₀) * u₀ := congrArg (fun z ↦ z * u₀) hvw
        _ = w := Nat.div_mul_cancel huw
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, hv, huvEq⟩ := Finset.mem_image.mp hx₂
    have hvV : v ∈ V := Finset.mem_of_mem_erase hv
    have hvne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    have hv₀lt : v₀ < v := (V.min'_le v hvV).lt_of_ne (Ne.symm hvne)
    have hu₀le : u₀ ≤ u := U.min'_le u hu
    have huv₀ : u ∣ v₀ := hcrossU u hu v₀ hv₀
    have hu₀v : u₀ ∣ v := hcrossU u₀ hu₀ v hvV
    have hvle : v ≤ v₀ := by
      calc
        v = (v / u₀) * u₀ := (Nat.div_mul_cancel hu₀v).symm
        _ = (v₀ / u) * u₀ := by rw [huvEq]
        _ ≤ (v₀ / u) * u := Nat.mul_le_mul_left (v₀ / u) hu₀le
        _ = v₀ := Nat.div_mul_cancel huv₀
    exact (not_le_of_gt hv₀lt) hvle
  let R := S₁ ∪ S₂
  have hRcard : R.card = A.card - 1 := by
    dsimp only [R]
    rw [Finset.card_union_of_disjoint hSdisj, hS₁card, hS₂card, hUcard]
    have hVpos : 0 < V.card := Finset.card_pos.mpr hVne
    omega
  let T := (Finset.Ico 1 A.card).erase q
  have hratio_mem_T : ∀ u ∈ U, ∀ v ∈ V, v / u ∈ T := by
    intro u hu v hv
    have huv : u ∣ v := hcrossU u hu v hv
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hv0 : v ≠ 0 := fun h ↦ h₀ (h ▸ hvA)
    have hu0 : 0 < u := Nat.pos_of_dvd_of_pos huv (Nat.pos_of_ne_zero hv0)
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · intro heq
      have hqratio : q ∣ v / u := heq ▸ dvd_refl q
      have hqv : q ∣ v := by
        rw [← Nat.div_mul_cancel huv]
        exact dvd_mul_of_dvd_left hqratio u
      exact (Finset.mem_filter.mp hv).2 hqv
    · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) huv) hu0
    · obtain ⟨c, hc, hcu⟩ := Finset.mem_image.mp hu
      have hcA : c ∈ A := (Finset.mem_filter.mp hc).1
      have hc0 : c ≠ 0 := fun h ↦ h₀ (h ▸ hcA)
      have hqc : q ∣ c := (Finset.mem_filter.mp hc).2
      have hg : c.gcd v = u := by
        have hgprod : q * c.gcd v = c := by
          have hgpos : 0 < c.gcd v := Nat.gcd_pos_of_pos_left v (Nat.pos_of_ne_zero hc0)
          have hqv : ¬q ∣ v := (Finset.mem_filter.mp hv).2
          have hqg : ¬q ∣ c.gcd v := fun h ↦ hqv (h.trans (Nat.gcd_dvd_right c v))
          have hqquot : q ∣ c / c.gcd v := by
            have hp : q ∣ (c / c.gcd v) * c.gcd v := by
              rw [Nat.div_mul_cancel (Nat.gcd_dvd_left c v)]
              exact hqc
            exact (hq.dvd_mul.mp hp).resolve_right hqg
          have hquotpos : 0 < c / c.gcd v :=
            Nat.div_pos (Nat.gcd_le_left v (Nat.pos_of_ne_zero hc0)) hgpos
          have hquotlt := div_gcd_lt_card_of_not_grahamBound A hbad hcA hvA hc0
          obtain ⟨k, hk⟩ := hqquot
          have hkpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hquotpos)
          have hkone : k = 1 := by
            by_contra hk1
            have hk2 : 2 ≤ k := by omega
            have htwo : 2 * q ≤ c / c.gcd v := by
              calc
                2 * q = q * 2 := Nat.mul_comm 2 q
                _ ≤ q * k := Nat.mul_le_mul_left q hk2
                _ = c / c.gcd v := hk.symm
            omega
          have hquoteq : c / c.gcd v = q := by simpa [hkone] using hk
          calc
            q * c.gcd v = (c / c.gcd v) * c.gcd v := by rw [hquoteq]
            _ = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c v)
        have hcprod : q * (c / q) = c := by
          simpa [mul_comm] using Nat.mul_div_cancel' hqc
        have hgg : c.gcd v = c / q :=
          Nat.mul_left_cancel hq.pos (hgprod.trans hcprod.symm)
        simpa [hcu] using hgg
      have hlt := div_gcd_lt_card_of_not_grahamBound A hbad hvA hcA hv0
      rw [Nat.gcd_comm v c, hg] at hlt
      exact hlt
  have hRsub : R ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact hratio_mem_T u hu v₀ hv₀
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact hratio_mem_T u₀ hu₀ v (Finset.mem_of_mem_erase hv)
  have hqT : q ∈ Finset.Ico 1 A.card := Finset.mem_Ico.mpr ⟨hq.one_le, hqn⟩
  have hTcard : T.card = A.card - 2 := by
    dsimp only [T]
    rw [Finset.card_erase_of_mem hqT, Nat.card_Ico]
    omega
  have hRupper : R.card ≤ A.card - 2 :=
    (Finset.card_le_card hRsub).trans_eq hTcard
  omega

private lemma gcd_mul_cross_of_coprime {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hab : a.Coprime b) (hcd : c.Coprime d) :
    (a * c).gcd (b * d) = a.gcd d * b.gcd c := by
  apply Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _
      (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hc))).ne'
    (Nat.mul_ne_zero (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hb))
  intro q
  have habf : min (a.factorization q) (b.factorization q) = 0 := by
    have h := congrArg (fun f ↦ f q) (Nat.factorization_gcd ha hb)
    rw [hab.gcd_eq_one, Nat.factorization_one] at h
    change 0 = min (a.factorization q) (b.factorization q) at h
    exact h.symm
  have hcdf : min (c.factorization q) (d.factorization q) = 0 := by
    have h := congrArg (fun f ↦ f q) (Nat.factorization_gcd hc hd)
    rw [hcd.gcd_eq_one, Nat.factorization_one] at h
    change 0 = min (c.factorization q) (d.factorization q) at h
    exact h.symm
  rw [Nat.factorization_gcd (Nat.mul_ne_zero ha hc) (Nat.mul_ne_zero hb hd),
    Nat.factorization_mul ha hc, Nat.factorization_mul hb hd,
    Nat.factorization_mul (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hb),
    Nat.factorization_gcd ha hd, Nat.factorization_gcd hb hc]
  change min (a.factorization q + c.factorization q)
      (b.factorization q + d.factorization q) =
    min (a.factorization q) (d.factorization q) +
      min (b.factorization q) (c.factorization q)
  omega

private lemma div_gcd_mul_right (x y c : ℕ) (hc : 0 < c) :
    (x * c) / (x * c).gcd (y * c) = x / x.gcd y := by
  rw [Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ hc]

private lemma coprime_prime_sub {p α : ℕ} (hp : p.Prime) (hα : 0 < α)
    (hαp : α < p) : α.Coprime (p - α) := by
  rw [Nat.coprime_sub_self_right hαp.le]
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hα hαp)).symm

private lemma factor_closeness {N α β d₁ d₂ : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hαβ : α.Coprime β) (hd : d₁.Coprime d₂)
    (hsq : N * N < 2 * (α * α))
    (hα₁₂ : (α * d₁) / (α * d₁).gcd (β * d₂) < N)
    (hα₂₁ : (α * d₂) / (α * d₂).gcd (β * d₁) < N)
    (hβ₁₂ : (β * d₁) / (β * d₁).gcd (α * d₂) < N)
    (hβ₂₁ : (β * d₂) / (β * d₂).gcd (α * d₁) < N) :
    d₁ = d₁.gcd α * d₁.gcd β ∧
    d₂ = d₂.gcd α * d₂.gcd β ∧
    α * d₁.gcd α < N * d₂.gcd α ∧
    α * d₂.gcd α < N * d₁.gcd α ∧
    β * d₁.gcd β < N * d₂.gcd β ∧
    β * d₂.gcd β < N * d₁.gcd β := by
  let X₁ := d₁.gcd α
  let Y₁ := d₁.gcd β
  let X₂ := d₂.gcd α
  let Y₂ := d₂.gcd β
  have hX₁ : 0 < X₁ := Nat.gcd_pos_of_pos_left α hd₁
  have hY₁ : 0 < Y₁ := Nat.gcd_pos_of_pos_left β hd₁
  have hX₂ : 0 < X₂ := Nat.gcd_pos_of_pos_left α hd₂
  have hY₂ : 0 < Y₂ := Nat.gcd_pos_of_pos_left β hd₂
  have hXY₁ : X₁ * Y₁ ∣ d₁ := by
    apply (hαβ.gcd_both d₁ d₁).mul_dvd_of_dvd_of_dvd
    · exact Nat.gcd_dvd_left d₁ α
    · exact Nat.gcd_dvd_left d₁ β
  have hXY₂ : X₂ * Y₂ ∣ d₂ := by
    apply (hαβ.gcd_both d₂ d₂).mul_dvd_of_dvd_of_dvd
    · exact Nat.gcd_dvd_left d₂ α
    · exact Nat.gcd_dvd_left d₂ β
  let Z₁ := d₁ / (X₁ * Y₁)
  let Z₂ := d₂ / (X₂ * Y₂)
  have hZ₁ : 0 < Z₁ := Nat.div_pos (Nat.le_of_dvd hd₁ hXY₁)
    (Nat.mul_pos hX₁ hY₁)
  have hZ₂ : 0 < Z₂ := Nat.div_pos (Nat.le_of_dvd hd₂ hXY₂)
    (Nat.mul_pos hX₂ hY₂)
  have hd₁eq : d₁ = X₁ * Y₁ * Z₁ := by
    simpa [Z₁, mul_comm] using (Nat.div_mul_cancel hXY₁).symm
  have hd₂eq : d₂ = X₂ * Y₂ * Z₂ := by
    simpa [Z₂, mul_comm] using (Nat.div_mul_cancel hXY₂).symm
  have hgα₁₂ : (α * d₁).gcd (β * d₂) = X₂ * Y₁ := by
    rw [gcd_mul_cross_of_coprime hα.ne' hβ.ne' hd₁.ne' hd₂.ne' hαβ hd]
    simp only [X₂, Y₁, Nat.gcd_comm]
  have hgα₂₁ : (α * d₂).gcd (β * d₁) = X₁ * Y₂ := by
    rw [gcd_mul_cross_of_coprime hα.ne' hβ.ne' hd₂.ne' hd₁.ne' hαβ hd.symm]
    simp only [X₁, Y₂, Nat.gcd_comm]
  have hgβ₁₂ : (β * d₁).gcd (α * d₂) = Y₂ * X₁ := by
    rw [gcd_mul_cross_of_coprime hβ.ne' hα.ne' hd₁.ne' hd₂.ne' hαβ.symm hd]
    simp only [Y₂, X₁, Nat.gcd_comm]
  have hgβ₂₁ : (β * d₂).gcd (α * d₁) = Y₁ * X₂ := by
    rw [gcd_mul_cross_of_coprime hβ.ne' hα.ne' hd₂.ne' hd₁.ne' hαβ.symm hd.symm]
    simp only [Y₁, X₂, Nat.gcd_comm]
  have hiα₁₂ : α * X₁ * Z₁ < N * X₂ := by
    rw [hgα₁₂, Nat.div_lt_iff_lt_mul (Nat.mul_pos hX₂ hY₁)] at hα₁₂
    rw [hd₁eq] at hα₁₂
    apply (Nat.mul_lt_mul_right hY₁).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hα₁₂
  have hiα₂₁ : α * X₂ * Z₂ < N * X₁ := by
    rw [hgα₂₁, Nat.div_lt_iff_lt_mul (Nat.mul_pos hX₁ hY₂)] at hα₂₁
    rw [hd₂eq] at hα₂₁
    apply (Nat.mul_lt_mul_right hY₂).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hα₂₁
  have hprod : α * α * (Z₁ * Z₂) < N * N := by
    have hm := mul_lt_mul hiα₁₂ hiα₂₁.le
      (Nat.mul_pos (Nat.mul_pos hα hX₂) hZ₂) (Nat.zero_le (N * X₂))
    have hm' : (α * α * (Z₁ * Z₂)) * (X₁ * X₂) <
        (N * N) * (X₁ * X₂) := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
    exact (Nat.mul_lt_mul_right (Nat.mul_pos hX₁ hX₂)).mp hm'
  have hZone : Z₁ * Z₂ = 1 := by
    have hlt : α * α * (Z₁ * Z₂) < α * α * 2 := by
      exact hprod.trans (by simpa only [mul_comm] using hsq)
    have hlt' : Z₁ * Z₂ < 2 :=
      (Nat.mul_lt_mul_left (Nat.mul_pos hα hα)).mp hlt
    have hpos : 0 < Z₁ * Z₂ := Nat.mul_pos hZ₁ hZ₂
    omega
  have hz₁one : Z₁ = 1 := Nat.dvd_one.mp ⟨Z₂, hZone.symm⟩
  have hz₂one : Z₂ = 1 :=
    Nat.dvd_one.mp ⟨Z₁, by simpa [mul_comm] using hZone.symm⟩
  have hd₁fac : d₁ = X₁ * Y₁ := by simpa [hz₁one] using hd₁eq
  have hd₂fac : d₂ = X₂ * Y₂ := by simpa [hz₂one] using hd₂eq
  have hiβ₁₂ : β * Y₁ < N * Y₂ := by
    rw [hgβ₁₂, Nat.div_lt_iff_lt_mul (Nat.mul_pos hY₂ hX₁)] at hβ₁₂
    rw [hd₁fac] at hβ₁₂
    apply (Nat.mul_lt_mul_right hX₁).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hβ₁₂
  have hiβ₂₁ : β * Y₂ < N * Y₁ := by
    rw [hgβ₂₁, Nat.div_lt_iff_lt_mul (Nat.mul_pos hY₁ hX₂)] at hβ₂₁
    rw [hd₂fac] at hβ₂₁
    apply (Nat.mul_lt_mul_right hX₂).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hβ₂₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [X₁, Y₁] using hd₁fac
  · simpa only [X₂, Y₂] using hd₂fac
  · simpa only [X₁, X₂] using (by simpa [hz₁one] using hiα₁₂)
  · simpa only [X₁, X₂] using (by simpa [hz₂one] using hiα₂₁)
  · simpa only [Y₁, Y₂] using hiβ₁₂
  · simpa only [Y₁, Y₂] using hiβ₂₁

private lemma factor_closeness_of_counterexample (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {α β d₁ d₂ c : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hc : 0 < c)
    (hαβ : α.Coprime β) (hd : d₁.Coprime d₂)
    (hsq : A.card * A.card < 2 * (α * α))
    (hαd₁ : α * d₁ * c ∈ A) (hβd₁ : β * d₁ * c ∈ A)
    (hαd₂ : α * d₂ * c ∈ A) (hβd₂ : β * d₂ * c ∈ A) :
    d₁ = d₁.gcd α * d₁.gcd β ∧
    d₂ = d₂.gcd α * d₂.gcd β ∧
    α * d₁.gcd α < A.card * d₂.gcd α ∧
    α * d₂.gcd α < A.card * d₁.gcd α ∧
    β * d₁.gcd β < A.card * d₂.gcd β ∧
    β * d₂.gcd β < A.card * d₁.gcd β := by
  apply factor_closeness hα hβ hd₁ hd₂ hαβ hd hsq
  · have h := div_gcd_lt_card_of_not_grahamBound A hbad hαd₁ hβd₂
      (Nat.mul_ne_zero (Nat.mul_ne_zero hα.ne' hd₁.ne') hc.ne')
    simpa only [div_gcd_mul_right (α * d₁) (β * d₂) c hc] using h
  · have h := div_gcd_lt_card_of_not_grahamBound A hbad hαd₂ hβd₁
      (Nat.mul_ne_zero (Nat.mul_ne_zero hα.ne' hd₂.ne') hc.ne')
    simpa only [div_gcd_mul_right (α * d₂) (β * d₁) c hc] using h
  · have h := div_gcd_lt_card_of_not_grahamBound A hbad hβd₁ hαd₂
      (Nat.mul_ne_zero (Nat.mul_ne_zero hβ.ne' hd₁.ne') hc.ne')
    simpa only [div_gcd_mul_right (β * d₁) (α * d₂) c hc] using h
  · have h := div_gcd_lt_card_of_not_grahamBound A hbad hβd₂ hαd₁
      (Nat.mul_ne_zero (Nat.mul_ne_zero hβ.ne' hd₂.ne') hc.ne')
    simpa only [div_gcd_mul_right (β * d₂) (α * d₁) c hc] using h

private lemma gcd_quotients_sum_prime_of_folded_eq (A : Finset ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A)
    {p a b : ℕ} (hp : p.Prime) (hlower : A.card < p)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hfold : foldedResidue p a = foldedResidue p b) :
    a / a.gcd b + b / a.gcd b = p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpfree {x : ℕ} (hx : x ∈ A) : ¬p ∣ x :=
    prime_not_dvd_of_card_le A h₀ hgcd hbad hp (Nat.le_of_lt hlower) hx
  have ha0 : a ≠ 0 := fun hz ↦ h₀ (hz ▸ ha)
  have hb0 : b ≠ 0 := fun hz ↦ h₀ (hz ▸ hb)
  have hqa : a / a.gcd b < p :=
    (div_gcd_lt_card_of_not_grahamBound A hbad ha hb ha0).trans hlower
  have hqbRaw : b / b.gcd a < p :=
    (div_gcd_lt_card_of_not_grahamBound A hbad hb ha hb0).trans hlower
  have hqb : b / a.gcd b < p := by simpa [Nat.gcd_comm] using hqbRaw
  rcases foldedResidue_eq_iff hp.pos (hpfree ha) (hpfree hb) hfold with hsame | hsum
  · have hcast : (a : ZMod p) = (b : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' a b p).mpr hsame
    exact (hab (residue_inj_of_div_gcd_lt hp ha0 hb0 (hpfree ha)
      hqa hqb hcast)).elim
  · let g := a.gcd b
    let x := a / g
    let y := b / g
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
    have hga : g * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hgb : g * y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hpg : ¬p ∣ g := fun h ↦ (hpfree ha) (h.trans (Nat.gcd_dvd_left a b))
    have hcg0 : (g : ZMod p) ≠ 0 := by
      intro hz
      exact hpg ((ZMod.natCast_eq_zero_iff g p).mp hz)
    have hpab : p ∣ a + b := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hsum, Nat.mod_self]
    have hcastsum : (a : ZMod p) + (b : ZMod p) = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact hpab
    have hfactor : (g : ZMod p) * ((x : ZMod p) + (y : ZMod p)) = 0 := by
      rw [mul_add]
      calc
        (g : ZMod p) * x + (g : ZMod p) * y =
            ((g * x : ℕ) : ZMod p) + ((g * y : ℕ) : ZMod p) := by
              rw [Nat.cast_mul, Nat.cast_mul]
        _ = (a : ZMod p) + (b : ZMod p) := by rw [hga, hgb]
        _ = 0 := hcastsum
    have hxycast : (x : ZMod p) + (y : ZMod p) = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left hcg0
    have hpxy : p ∣ x + y := by
      apply (ZMod.natCast_eq_zero_iff (x + y) p).mp
      simpa only [Nat.cast_add] using hxycast
    have hxpos : 0 < x :=
      Nat.div_pos (Nat.gcd_le_left b (Nat.pos_of_ne_zero ha0)) hgpos
    have hypos : 0 < y :=
      Nat.div_pos (Nat.gcd_le_right a (Nat.pos_of_ne_zero hb0)) hgpos
    have hxlt : x < p := by simpa only [x, g] using hqa
    have hylt : y < p := by simpa only [y, g] using hqb
    have hxy : x + y = p :=
      Nat.eq_of_dvd_of_lt_two_mul (by omega) hpxy (by omega)
    simpa only [g, x, y] using hxy

private lemma card_J_le_representationPairs (A : Finset ℕ) (h₀ : 0 ∉ A)
    (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A) {p : ℕ} (hp : p.Prime)
    (hlower : A.card < p) (hupper : p < 2 * A.card) :
    (Finset.Icc ((p + 1) / 2) A.card).card ≤ (representationPairs A p).card := by
  classical
  have hpfree {a : ℕ} (ha : a ∈ A) : ¬p ∣ a :=
    prime_not_dvd_of_card_le A h₀ hgcd hbad hp (Nat.le_of_lt hlower) ha
  let R := A.filter fun a ↦ foldedMin A p a = a
  let E := A.filter fun a ↦ foldedMin A p a ≠ a
  have hpartition : R.card + E.card = A.card := by
    simpa only [R, E] using
      (Finset.card_filter_add_card_filter_not
        (s := A) (p := fun a ↦ foldedMin A p a = a))
  let color : {a // a ∈ R} → Fin (p / 2) := fun a ↦
    ⟨foldedResidue p a.1 - 1, by
      have haA : a.1 ∈ A := (Finset.mem_filter.mp a.2).1
      have hpos := foldedResidue_pos hp.pos (hpfree haA)
      have hle := foldedResidue_le_div_two (a := a.1) hp.pos
      omega⟩
  have hcolor : Function.Injective color := by
    intro a b hab
    apply Subtype.ext
    have haA : a.1 ∈ A := (Finset.mem_filter.mp a.2).1
    have hbA : b.1 ∈ A := (Finset.mem_filter.mp b.2).1
    have hapos := foldedResidue_pos hp.pos (hpfree haA)
    have hbpos := foldedResidue_pos hp.pos (hpfree hbA)
    have hval := congrArg Fin.val hab
    have hfold : foldedResidue p a.1 = foldedResidue p b.1 := by
      dsimp only [color] at hval
      omega
    have hmins := foldedMin_eq_of_color haA hbA hfold
    have harep : foldedMin A p a.1 = a.1 := (Finset.mem_filter.mp a.2).2
    have hbrep : foldedMin A p b.1 = b.1 := (Finset.mem_filter.mp b.2).2
    exact harep.symm.trans (hmins.trans hbrep)
  have hRcard : R.card ≤ p / 2 := by
    have hle := Fintype.card_le_of_injective color hcolor
    simpa using hle
  have hpne : p ≠ 2 := by
    intro hp2
    rw [hp2] at hlower hupper
    omega
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hpne)
  have hJcard : (Finset.Icc ((p + 1) / 2) A.card).card = A.card - p / 2 := by
    rw [Nat.card_Icc]
    omega
  have hJleE : (Finset.Icc ((p + 1) / 2) A.card).card ≤ E.card := by
    rw [hJcard]
    omega
  let collisionMap : ℕ → ((α : ℕ) × ℕ) := fun a ↦
    ⟨a / (foldedMin A p a).gcd a, (foldedMin A p a).gcd a⟩
  have hmaps : Set.MapsTo collisionMap (↑E : Set ℕ) (↑(representationPairs A p)) := by
    intro a haE
    have haE' : a ∈ E := haE
    have haA : a ∈ A := (Finset.mem_filter.mp haE').1
    have hne : foldedMin A p a ≠ a := (Finset.mem_filter.mp haE').2
    let b := foldedMin A p a
    let g := b.gcd a
    have hbA : b ∈ A := foldedMin_mem haA
    have hfold : foldedResidue p b = foldedResidue p a := foldedMin_color haA
    have hble : b ≤ a := foldedMin_le haA haA rfl
    have hblt : b < a := hble.lt_of_ne hne
    have hb0 : b ≠ 0 := fun hz ↦ h₀ (hz ▸ hbA)
    have ha0 : a ≠ 0 := fun hz ↦ h₀ (hz ▸ haA)
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hb0)
    have hgb : (b / g) * g = b := by
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left b a)
    have hga : (a / g) * g = a := by
      exact Nat.div_mul_cancel (Nat.gcd_dvd_right b a)
    have hsum : b / g + a / g = p := by
      simpa only [b, g] using gcd_quotients_sum_prime_of_folded_eq A h₀ hgcd hbad hp
        hlower hbA haA hne hfold
    have hquotorder : b / g < a / g := by
      apply (Nat.mul_lt_mul_right hgpos).mp
      simpa only [hgb, hga] using hblt
    have hαpos : 0 < a / g := by omega
    have hαlower : (p + 1) / 2 ≤ a / g := by omega
    have hαlt : a / g < A.card := by
      have h := div_gcd_lt_card_of_not_grahamBound A hbad haA hbA ha0
      simpa only [g, Nat.gcd_comm] using h
    have hβ : p - a / g = b / g := by omega
    change (⟨a / g, g⟩ : (α : ℕ) × ℕ) ∈ representationPairs A p
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hαlower, hαlt.le⟩, ?_⟩
    rw [mem_representedMultipliers hαpos]
    refine ⟨hgpos, ?_, ?_⟩
    · rw [hga]
      exact haA
    rw [hβ]
    rw [hgb]
    exact hbA
  have hinj : Set.InjOn collisionMap (↑E : Set ℕ) := by
    intro a ha b hb hab
    have hprod := congrArg (fun z : (α : ℕ) × ℕ ↦ z.1 * z.2) hab
    dsimp only [collisionMap] at hprod
    calc
      a = (a / (foldedMin A p a).gcd a) * (foldedMin A p a).gcd a :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_right (foldedMin A p a) a)).symm
      _ = (b / (foldedMin A p b).gcd b) * (foldedMin A p b).gcd b := hprod
      _ = b := Nat.div_mul_cancel (Nat.gcd_dvd_right (foldedMin A p b) b)
  exact hJleE.trans (Finset.card_le_card_of_injOn collisionMap hmaps hinj)

private lemma zero_card_le_representation_excess (A : Finset ℕ) (h₀ : 0 ∉ A)
    (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A) {p : ℕ} (hp : p.Prime)
    (hlower : A.card < p) (hupper : p < 2 * A.card) :
    ((Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
        representationCount A p α = 0).card ≤
      ((Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
        2 ≤ representationCount A p α).sum fun α ↦ representationCount A p α - 1 := by
  apply zero_card_le_excess
  calc
    (Finset.Icc ((p + 1) / 2) A.card).card ≤
        (representationPairs A p).card :=
      card_J_le_representationPairs A h₀ hgcd hbad hp hlower hupper
    _ = (Finset.Icc ((p + 1) / 2) A.card).sum
        (representationCount A p) := by
      rw [representationPairs, Finset.card_sigma]
      rfl

private lemma lcm_div_gcd_eq (a : ℕ) (ha : a ≠ 0) (S : Finset ℕ) :
    S.lcm (fun b ↦ a / a.gcd b) = a / a.gcd (S.gcd id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.div_self (Nat.pos_of_ne_zero ha)]
  | @insert b S hb ih =>
      rw [Finset.lcm_insert, Finset.gcd_insert, ih]
      change Nat.lcm (a / a.gcd b) (a / a.gcd (S.gcd id)) =
        a / a.gcd (b.gcd (S.gcd id))
      rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left a b)
        (Nat.gcd_dvd_left a (S.gcd id))]
      have hden : (a.gcd b).gcd (a.gcd (S.gcd id)) =
          a.gcd (b.gcd (S.gcd id)) := by
        rw [Nat.gcd_assoc, Nat.gcd_left_comm b a (S.gcd id), ← Nat.gcd_assoc,
          Nat.gcd_self]
      rw [hden]

private lemma normalize_represented_dvd_product (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {α β : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α.Coprime β)
    (hsq : A.card * A.card < 2 * (α * α))
    (hD : (representedMultipliers A α β).Nonempty) :
    ∀ d ∈ normalize (representedMultipliers A α β), d ∣ α * β := by
  classical
  let D := representedMultipliers A α β
  let B := normalize D
  let c := D.gcd id
  have hD₀ : 0 ∉ D := representedMultipliers_nonzero hα
  have hc : 0 < c := gcd_pos D hD₀ hD
  have hBgcd : B.gcd id = 1 := normalize_gcd D hD₀ hD
  have hrepresented : ∀ {d}, d ∈ B →
      0 < d ∧ α * d * c ∈ A ∧ β * d * c ∈ A := by
    intro d hd
    change d ∈ D.image (fun e ↦ e / D.gcd id) at hd
    obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp hd
    have he := (mem_representedMultipliers hα).mp heD
    have hce : D.gcd id ∣ e := Finset.gcd_dvd heD
    have heq : e / D.gcd id * D.gcd id = e := Nat.div_mul_cancel hce
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd he.1 hce) hc
    · change α * (e / D.gcd id) * D.gcd id ∈ A
      rw [mul_assoc, heq]
      exact he.2.1
    · change β * (e / D.gcd id) * D.gcd id ∈ A
      rw [mul_assoc, heq]
      exact he.2.2
  intro d hdB
  have hdpos := (hrepresented hdB).1
  have hlocal : ∀ e ∈ B, d / d.gcd e ∣ α * β := by
    intro e heB
    have hepos := (hrepresented heB).1
    let g := d.gcd e
    let d' := d / g
    let e' := e / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left e hdpos
    have hd' : 0 < d' := Nat.div_pos (Nat.gcd_le_left e hdpos) hg
    have he' : 0 < e' := Nat.div_pos (Nat.gcd_le_right d hepos) hg
    have hcop : d'.Coprime e' := Nat.coprime_div_gcd_div_gcd hg
    have hdexpand : d' * (g * c) = d * c := by
      calc
        d' * (g * c) = (d' * g) * c := by simp only [mul_assoc]
        _ = d * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d e)]
    have heexpand : e' * (g * c) = e * c := by
      calc
        e' * (g * c) = (e' * g) * c := by simp only [mul_assoc]
        _ = e * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d e)]
    have hfac := factor_closeness_of_counterexample A hbad hα hβ hd' he'
      (Nat.mul_pos hg hc) hαβ hcop hsq
      (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact (hrepresented hdB).2.1)
      (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact (hrepresented hdB).2.2)
      (by rw [mul_assoc, heexpand, ← mul_assoc]; exact (hrepresented heB).2.1)
      (by rw [mul_assoc, heexpand, ← mul_assoc]; exact (hrepresented heB).2.2)
    change d' ∣ α * β
    rw [hfac.1]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right d' α) (Nat.gcd_dvd_right d' β)
  have hlcm : B.lcm (fun e ↦ d / d.gcd e) ∣ α * β := Finset.lcm_dvd hlocal
  rw [lcm_div_gcd_eq d hdpos.ne' B, hBgcd, Nat.gcd_one_right, Nat.div_one] at hlcm
  exact hlcm

private lemma gcd_div_gcd_eq_component {α β d e : ℕ}
    (hαβ : α.Coprime β) (hd : 0 < d) (he : 0 < e)
    (hdfac : d = d.gcd α * d.gcd β)
    (hefac : e = e.gcd α * e.gcd β) :
    (d / d.gcd e).gcd α = d.gcd α / (d.gcd α).gcd (e.gcd α) := by
  let u := d.gcd α
  let v := d.gcd β
  let x := e.gcd α
  let y := e.gcd β
  have hu : 0 < u := Nat.gcd_pos_of_pos_left α hd
  have hv : 0 < v := Nat.gcd_pos_of_pos_left β hd
  have hx : 0 < x := Nat.gcd_pos_of_pos_left α he
  have hy : 0 < y := Nat.gcd_pos_of_pos_left β he
  have huα : u ∣ α := Nat.gcd_dvd_right d α
  have hvβ : v ∣ β := Nat.gcd_dvd_right d β
  have hxα : x ∣ α := Nat.gcd_dvd_right e α
  have hyβ : y ∣ β := Nat.gcd_dvd_right e β
  have huy : u.Coprime y := Nat.Coprime.of_dvd huα hyβ hαβ
  have hvx : v.Coprime x := Nat.Coprime.of_dvd hvβ hxα hαβ.symm
  have hgde : d.gcd e = u.gcd x * v.gcd y := by
    rw [hdfac, hefac]
    change (u * v).gcd (x * y) = u.gcd x * v.gcd y
    rw [mul_comm x y,
      gcd_mul_cross_of_coprime hu.ne' hy.ne' hv.ne' hx.ne' huy hvx]
    simp only [Nat.gcd_comm y v]
  have hdiv : d / d.gcd e =
      (u / u.gcd x) * (v / v.gcd y) := by
    rw [hgde, hdfac]
    exact (Nat.div_mul_div_comm (Nat.gcd_dvd_left u x)
      (Nat.gcd_dvd_left v y)).symm
  have huv : u / u.gcd x ∣ α :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u x)).trans huα
  have hvv : v / v.gcd y ∣ β :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left v y)).trans hvβ
  have hcop : (v / v.gcd y).Coprime α :=
    Nat.Coprime.of_dvd hvv dvd_rfl hαβ.symm
  rw [hdiv, mul_comm]
  exact Nat.gcd_mul_of_coprime_of_dvd hcop huv

private def factorTriples (N D n : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  (Finset.Icc 1 n ×ˢ (Finset.Icc 1 D ×ˢ Finset.Icc 1 D)).filter fun t ↦
    n = t.1 * t.2.1 * t.2.2 ∧ t.2.1 < t.2.2 ∧
      n * t.2.2 ≤ N * t.2.1

private def kCount (N D n : ℕ) : ℕ := (factorTriples N D n).card

private lemma mem_factorTriples {N D n l X₁ X₂ : ℕ} :
    (l, (X₁, X₂)) ∈ factorTriples N D n ↔
      1 ≤ l ∧ l ≤ n ∧ 1 ≤ X₁ ∧ X₁ ≤ D ∧ 1 ≤ X₂ ∧ X₂ ≤ D ∧
        n = l * X₁ * X₂ ∧ X₁ < X₂ ∧ n * X₂ ≤ N * X₁ := by
  simp only [factorTriples, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  tauto

private lemma factorTriple_multiplier_mul_le_gap_sq
    {N D n l X₁ X₂ : ℕ} (ht : (l, (X₁, X₂)) ∈ factorTriples N D n) :
    l * N ≤ (N - n) ^ 2 := by
  have h := mem_factorTriples.mp ht
  have hl : 0 < l := by omega
  have hX₁ : 0 < X₁ := by omega
  have hX₂ : 0 < X₂ := by omega
  have hn : 0 < n := by rw [h.2.2.2.2.2.2.1]; positivity
  have hnN : n ≤ N := by
    have hposX₂ : 0 < n * X₂ := Nat.mul_pos hn hX₂
    have hNX₁pos : 0 < N * X₁ := hposX₂.trans_le h.2.2.2.2.2.2.2.2
    by_contra hnot
    have hNn : N < n := Nat.lt_of_not_ge hnot
    have hstrict : N * X₁ < n * X₂ := by
      calc
        N * X₁ < n * X₁ := (Nat.mul_lt_mul_right hX₁).mpr hNn
        _ ≤ n * X₂ := Nat.mul_le_mul_left n (by omega)
    omega
  let δ := N - n
  have hδadd : δ + n = N := Nat.sub_add_cancel hnN
  have hsucc : X₁ + 1 ≤ X₂ := by omega
  have hnδX₁ : n ≤ δ * X₁ := by
    have haux : n * (X₁ + 1) ≤ N * X₁ :=
      (Nat.mul_le_mul_left n hsucc).trans h.2.2.2.2.2.2.2.2
    rw [← hδadd] at haux
    simp only [mul_add, mul_one, add_mul] at haux
    omega
  have hNδX₂ : N ≤ δ * X₂ := by
    rw [← hδadd]
    have hδmono : δ * X₁ + δ ≤ δ * X₂ := by
      calc
        δ * X₁ + δ = δ * (X₁ + 1) := by ring
        _ ≤ δ * X₂ := Nat.mul_le_mul_left δ hsucc
    omega
  have hmul : n * N ≤ (δ * X₁) * (δ * X₂) :=
    Nat.mul_le_mul hnδX₁ hNδX₂
  have hcancel : l * N * (X₁ * X₂) ≤ δ ^ 2 * (X₁ * X₂) := by
    calc
      l * N * (X₁ * X₂) = n * N := by
        rw [h.2.2.2.2.2.2.1]
        ring
      _ ≤ (δ * X₁) * (δ * X₂) := hmul
      _ = δ ^ 2 * (X₁ * X₂) := by ring
  exact Nat.le_of_mul_le_mul_right
    (by simpa only [mul_assoc] using hcancel) (Nat.mul_pos hX₁ hX₂)

private lemma factorTriple_multiplier_le_gap_sq_div
    {N D n l X₁ X₂ : ℕ} (hN : 0 < N)
    (ht : (l, (X₁, X₂)) ∈ factorTriples N D n) :
    l ≤ (N - n) ^ 2 / N := by
  apply (Nat.le_div_iff_mul_le hN).mpr
  simpa only [mul_comm] using factorTriple_multiplier_mul_le_gap_sq ht

private def firstMomentTriples (N D x : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  (Finset.Icc 1 ((N - x) ^ 2 / N) ×ˢ
      (Finset.Icc 1 D ×ˢ Finset.Icc 1 D)).filter fun t ↦
    t.2.1 < t.2.2 ∧ x ≤ t.1 * t.2.1 * t.2.2 ∧
      t.1 * t.2.1 * t.2.2 ≤ N ∧
      (t.1 * t.2.1 * t.2.2) * t.2.2 ≤ N * t.2.1

private lemma mem_firstMomentTriples {N D x l X₁ X₂ : ℕ} :
    (l, (X₁, X₂)) ∈ firstMomentTriples N D x ↔
      1 ≤ l ∧ l ≤ (N - x) ^ 2 / N ∧
      1 ≤ X₁ ∧ X₁ ≤ D ∧ 1 ≤ X₂ ∧ X₂ ≤ D ∧
      X₁ < X₂ ∧ x ≤ l * X₁ * X₂ ∧ l * X₁ * X₂ ≤ N ∧
      (l * X₁ * X₂) * X₂ ≤ N * X₁ := by
  simp only [firstMomentTriples, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  tauto

private lemma firstMomentTriples_mono_lower
    {N D x₁ x₂ : ℕ} (hxx : x₁ ≤ x₂) :
    firstMomentTriples N D x₂ ⊆ firstMomentTriples N D x₁ := by
  rintro ⟨l, X₁, X₂⟩ ht
  have h := mem_firstMomentTriples.mp ht
  have hgap : N - x₂ ≤ N - x₁ := Nat.sub_le_sub_left hxx N
  have hgapSq : (N - x₂) ^ 2 ≤ (N - x₁) ^ 2 :=
    pow_le_pow_left' hgap 2
  apply mem_firstMomentTriples.mpr
  exact ⟨h.1, h.2.1.trans (Nat.div_le_div_right hgapSq),
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, hxx.trans h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private lemma firstMomentTriples_mono_cap
    {N D₁ D₂ x : ℕ} (hDD : D₁ ≤ D₂) :
    firstMomentTriples N D₁ x ⊆ firstMomentTriples N D₂ x := by
  rintro ⟨l, X₁, X₂⟩ ht
  have h := mem_firstMomentTriples.mp ht
  apply mem_firstMomentTriples.mpr
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hDD,
    h.2.2.2.2.1, h.2.2.2.2.2.1.trans hDD,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private lemma sum_kCount_Icc_le_firstMomentTriples_card
    {N D x : ℕ} (hN : 0 < N) :
    (Finset.Icc x N).sum (kCount N D) ≤
      (firstMomentTriples N D x).card := by
  let S := (Finset.Icc x N).sigma fun n ↦ factorTriples N D n
  let forgetN : ((n : ℕ) × (ℕ × (ℕ × ℕ))) → (ℕ × (ℕ × ℕ)) :=
    fun z ↦ z.2
  have hmaps : Set.MapsTo forgetN (↑S : Set ((n : ℕ) × (ℕ × (ℕ × ℕ))))
      (↑(firstMomentTriples N D x) : Set (ℕ × (ℕ × ℕ))) := by
    rintro ⟨n, ⟨l, X₁, X₂⟩⟩ hz
    have hz' := Finset.mem_sigma.mp hz
    have hnI : n ∈ Finset.Icc x N := by simpa using hz'.1
    have htmem : (l, (X₁, X₂)) ∈ factorTriples N D n := by
      simpa using hz'.2
    have ht := mem_factorTriples.mp htmem
    have hgap : N - n ≤ N - x := by
      have hxn := (Finset.mem_Icc.mp hnI).1
      omega
    have hgapSq : (N - n) ^ 2 ≤ (N - x) ^ 2 :=
      pow_le_pow_left' hgap 2
    have hlcut : l ≤ (N - x) ^ 2 / N :=
      (factorTriple_multiplier_le_gap_sq_div hN htmem).trans
        (Nat.div_le_div_right hgapSq)
    apply mem_firstMomentTriples.mpr
    refine ⟨ht.1, hlcut, ht.2.2.1, ht.2.2.2.1,
      ht.2.2.2.2.1, ht.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · simpa only [← ht.2.2.2.2.2.2.1] using (Finset.mem_Icc.mp hnI).1
    · simpa only [← ht.2.2.2.2.2.2.1] using (Finset.mem_Icc.mp hnI).2
    · simpa only [← ht.2.2.2.2.2.2.1] using ht.2.2.2.2.2.2.2.2
  have hinj : Set.InjOn forgetN
      (↑S : Set ((n : ℕ) × (ℕ × (ℕ × ℕ)))) := by
    rintro ⟨n, ⟨l, X₁, X₂⟩⟩ hn
      ⟨m, ⟨k, Y₁, Y₂⟩⟩ hm heq
    have hnmem : (l, (X₁, X₂)) ∈ factorTriples N D n := by
      simpa using (Finset.mem_sigma.mp hn).2
    have hmmem : (k, (Y₁, Y₂)) ∈ factorTriples N D m := by
      simpa using (Finset.mem_sigma.mp hm).2
    have hn' := mem_factorTriples.mp hnmem
    have hm' := mem_factorTriples.mp hmmem
    change (l, (X₁, X₂)) = (k, (Y₁, Y₂)) at heq
    injection heq with hlk hXY
    injection hXY with hX₁ hX₂
    subst k
    subst Y₁
    subst Y₂
    have hnm : n = m :=
      hn'.2.2.2.2.2.2.1.trans hm'.2.2.2.2.2.2.1.symm
    subst m
    rfl
  calc
    (Finset.Icc x N).sum (kCount N D) = S.card := by
      simp only [S, Finset.card_sigma, kCount]
      rfl
    _ ≤ (firstMomentTriples N D x).card :=
      Finset.card_le_card_of_injOn forgetN hmaps hinj

private def squareMomentSide (N H l : ℕ) : ℕ :=
  Nat.sqrt (N / l) + 1 -
    ((N - H) ⌈/⌉ (l * Nat.sqrt (N / l)))

private def squareMomentEnvelope (N H : ℕ) :
    Finset ((l : ℕ) × (ℕ × ℕ)) :=
  (Finset.Icc 1 (H ^ 2 / N)).sigma fun l ↦
    let s := Nat.sqrt (N / l)
    let lo := (N - H) ⌈/⌉ (l * s)
    Finset.Icc lo s ×ˢ Finset.Icc lo s

private lemma firstMomentTriples_card_le_squareMomentEnvelope
    {N H : ℕ} (hN : 0 < N) (hHN : H ≤ N) :
    (firstMomentTriples N N (N - H)).card ≤
      (squareMomentEnvelope N H).card := by
  let toEnvelope : (ℕ × (ℕ × ℕ)) → ((l : ℕ) × (ℕ × ℕ)) :=
    fun t ↦ ⟨t.1, t.2⟩
  apply Finset.card_le_card_of_injOn
    (s := firstMomentTriples N N (N - H))
    (t := squareMomentEnvelope N H) toEnvelope
  · rintro ⟨l, X₁, X₂⟩ ht
    dsimp only [toEnvelope]
    have h := mem_firstMomentTriples.mp ht
    have hlpos : 0 < l := by omega
    have hX₁pos : 0 < X₁ := by omega
    have hX₂pos : 0 < X₂ := by omega
    have hlcut : l ≤ H ^ 2 / N := by
      simpa only [Nat.sub_sub_self hHN] using h.2.1
    have hX₂sq : l * X₂ ^ 2 ≤ N := by
      apply Nat.le_of_mul_le_mul_right (c := X₁) ?_ hX₁pos
      calc
        (l * X₂ ^ 2) * X₁ = (l * X₁ * X₂) * X₂ := by ring
        _ ≤ N * X₁ := h.2.2.2.2.2.2.2.2.2
    have hX₂sqDiv : X₂ ^ 2 ≤ N / l :=
      (Nat.le_div_iff_mul_le hlpos).2 (by simpa only [mul_comm] using hX₂sq)
    have hX₂sqrt : X₂ ≤ Nat.sqrt (N / l) := by
      exact (Nat.le_sqrt).2 (by simpa only [pow_two] using hX₂sqDiv)
    have hspos : 0 < Nat.sqrt (N / l) := hX₂pos.trans_le hX₂sqrt
    have hlowerMul : N - H ≤
        (l * Nat.sqrt (N / l)) * X₁ := by
      calc
        N - H ≤ l * X₁ * X₂ := h.2.2.2.2.2.2.2.1
        _ ≤ l * X₁ * Nat.sqrt (N / l) :=
          Nat.mul_le_mul_left (l * X₁) hX₂sqrt
        _ = (l * Nat.sqrt (N / l)) * X₁ := by ring
    have hloX₁ : (N - H) ⌈/⌉ (l * Nat.sqrt (N / l)) ≤ X₁ :=
      (ceilDiv_le_iff_le_mul (Nat.mul_pos hlpos hspos)).2 hlowerMul
    have hloX₂ : (N - H) ⌈/⌉ (l * Nat.sqrt (N / l)) ≤ X₂ :=
      hloX₁.trans (Nat.le_of_lt h.2.2.2.2.2.2.1)
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨h.1, hlcut⟩, ?_⟩
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hloX₁,
        (Nat.le_of_lt h.2.2.2.2.2.2.1).trans hX₂sqrt⟩,
      Finset.mem_Icc.mpr ⟨hloX₂, hX₂sqrt⟩⟩
  · rintro ⟨l, X₁, X₂⟩ _ ⟨k, Y₁, Y₂⟩ _ heq
    dsimp only [toEnvelope] at heq
    cases heq
    rfl

private lemma squareMomentEnvelope_card (N H : ℕ) :
    (squareMomentEnvelope N H).card =
      ∑ l ∈ Finset.Icc 1 (H ^ 2 / N), (squareMomentSide N H l) ^ 2 := by
  simp only [squareMomentEnvelope, squareMomentSide, Finset.card_sigma,
    Finset.card_product, Nat.card_Icc, pow_two]

private lemma firstMomentTriples_card_le_squareMoment_sum
    {N H : ℕ} (hN : 0 < N) (hHN : H ≤ N) :
    (firstMomentTriples N N (N - H)).card ≤
      ∑ l ∈ Finset.Icc 1 (H ^ 2 / N), (squareMomentSide N H l) ^ 2 := by
  calc
    (firstMomentTriples N N (N - H)).card ≤
        (squareMomentEnvelope N H).card :=
      firstMomentTriples_card_le_squareMomentEnvelope hN hHN
    _ = _ := squareMomentEnvelope_card N H

private lemma squareMomentSide_le_div_add_one
    {N H l : ℕ} (hHN : H ≤ N) (hl : 0 < l) :
    squareMomentSide N H l ≤
      H / (l * Nat.sqrt (N / l)) + 1 := by
  let s := Nat.sqrt (N / l)
  let m := l * s
  let lo := (N - H) ⌈/⌉ m
  by_cases hs : s = 0
  · simp [squareMomentSide, s, m, hs]
  have hspos : 0 < s := Nat.pos_of_ne_zero hs
  have hmpos : 0 < m := Nat.mul_pos hl hspos
  have hms : m * s ≤ N := by
    have hsquare : s * s ≤ N / l := by
      simpa only [s] using Nat.sqrt_le (N / l)
    have := (Nat.le_div_iff_mul_le hl).1 hsquare
    simpa only [m, mul_assoc, mul_comm, mul_left_comm] using this
  by_cases hlo : lo ≤ s + 1
  · have hlower : N - H ≤ m * lo := by
      exact (ceilDiv_le_iff_le_mul hmpos).1 le_rfl
    have hsideLo : squareMomentSide N H l + lo = s + 1 := by
      simpa only [squareMomentSide, s, m, lo] using Nat.sub_add_cancel hlo
    have hsum :
        m * squareMomentSide N H l + m * lo = m * (s + 1) := by
      rw [← Nat.mul_add, hsideLo]
    have hsideMul : m * squareMomentSide N H l ≤ H + m := by
      have hNH : N - H + H = N := Nat.sub_add_cancel hHN
      have hmss : m * (s + 1) = m * s + m := by ring
      omega
    have hdiv : squareMomentSide N H l ≤ (H + m) / m :=
      (Nat.le_div_iff_mul_le hmpos).2 (by
        simpa only [mul_comm] using hsideMul)
    simpa only [m, Nat.add_div_right _ hmpos] using hdiv
  · have hslo : s + 1 ≤ lo := by omega
    simp only [squareMomentSide, s, m, lo]
    rw [Nat.sub_eq_zero_of_le hslo]
    exact Nat.zero_le _

private lemma squareMoment_denominator_sq_lower
    {N H l : ℕ} (hN : 0 < N) (hHN : H ≤ N) (hl : 1 ≤ l)
    (hlcut : l ≤ H ^ 2 / N) :
    N * l ≤ 4 * (l * Nat.sqrt (N / l)) ^ 2 := by
  have hHsq : H ^ 2 ≤ N * H := by
    have := Nat.mul_le_mul_left H hHN
    nlinarith
  have hLleH : H ^ 2 / N ≤ H := Nat.div_le_of_le_mul hHsq
  have hlN : l ≤ N := hlcut.trans (hLleH.trans hHN)
  have hlpos : 0 < l := by omega
  have hqpos : 0 < N / l := Nat.div_pos hlN hlpos
  let s := Nat.sqrt (N / l)
  have hspos : 0 < s := by
    exact Nat.sqrt_pos.mpr hqpos
  have hroot : N / l < (s + 1) * (s + 1) := by
    simpa only [s] using Nat.lt_succ_sqrt (N / l)
  have hqfour : N / l < 4 * s ^ 2 := by
    nlinarith
  have hNfour : N < (4 * s ^ 2) * l :=
    (Nat.div_lt_iff_lt_mul hlpos).1 hqfour
  have hmul := (Nat.mul_lt_mul_right hlpos).2 hNfour
  have hmul' : N * l < 4 * (l * s) ^ 2 := by
    calc
      N * l < (4 * s ^ 2) * l * l := hmul
      _ = 4 * (l * s) ^ 2 := by ring
  simpa only [s] using hmul'.le

private lemma squareMomentSide_sq_real_le
    {N H l : ℕ} (hN : 0 < N) (hHN : H ≤ N) (hl : 1 ≤ l)
    (hlcut : l ≤ H ^ 2 / N) :
    ((squareMomentSide N H l : ℕ) : ℝ) ^ 2 ≤
      8 * (H : ℝ) ^ 2 / ((N : ℝ) * (l : ℝ)) + 2 := by
  let s := Nat.sqrt (N / l)
  let m := l * s
  have hlpos : 0 < l := by omega
  have hdenNat := squareMoment_denominator_sq_lower hN hHN hl hlcut
  have hLleH : H ^ 2 / N ≤ H := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_left H hHN
    nlinarith
  have hlN : l ≤ N := hlcut.trans (hLleH.trans hHN)
  have hqpos : 0 < N / l := Nat.div_pos hlN hlpos
  have hspos : 0 < s := by exact Nat.sqrt_pos.mpr hqpos
  have hmpos : 0 < m := Nat.mul_pos hlpos hspos
  have hsideNat := squareMomentSide_le_div_add_one hHN hlpos
  have hside : ((squareMomentSide N H l : ℕ) : ℝ) ≤
      (H : ℝ) / (m : ℝ) + 1 := by
    calc
      ((squareMomentSide N H l : ℕ) : ℝ) ≤
          ((H / m : ℕ) : ℝ) + 1 := by exact_mod_cast hsideNat
      _ ≤ (H : ℝ) / (m : ℝ) + 1 := by
        gcongr
        exact Nat.cast_div_le
  have hNmpos : 0 < (N : ℝ) * (l : ℝ) := by positivity
  have hmrealpos : 0 < (m : ℝ) ^ 2 := by positivity
  have hinv : (1 : ℝ) / (m : ℝ) ^ 2 ≤
      4 / ((N : ℝ) * (l : ℝ)) := by
    rw [div_le_div_iff₀ hmrealpos hNmpos]
    norm_num
    exact_mod_cast hdenNat
  have hfrac : (H : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤
      4 * (H : ℝ) ^ 2 / ((N : ℝ) * (l : ℝ)) := by
    calc
      (H : ℝ) ^ 2 / (m : ℝ) ^ 2 =
          (H : ℝ) ^ 2 * (1 / (m : ℝ) ^ 2) := by ring
      _ ≤ (H : ℝ) ^ 2 *
          (4 / ((N : ℝ) * (l : ℝ))) := by gcongr
      _ = 4 * (H : ℝ) ^ 2 / ((N : ℝ) * (l : ℝ)) := by ring
  have hnonneg : 0 ≤ ((squareMomentSide N H l : ℕ) : ℝ) := by positivity
  have hrhsnonneg : 0 ≤ (H : ℝ) / (m : ℝ) + 1 := by positivity
  calc
    ((squareMomentSide N H l : ℕ) : ℝ) ^ 2 ≤
        ((H : ℝ) / (m : ℝ) + 1) ^ 2 :=
      (sq_le_sq₀ hnonneg hrhsnonneg).2 hside
    _ ≤ 2 * ((H : ℝ) ^ 2 / (m : ℝ) ^ 2) + 2 := by
      have hsquare : 0 ≤ ((H : ℝ) - (m : ℝ)) ^ 2 := sq_nonneg _
      field_simp
      nlinarith
    _ ≤ 8 * (H : ℝ) ^ 2 / ((N : ℝ) * (l : ℝ)) + 2 := by
      calc
        2 * ((H : ℝ) ^ 2 / (m : ℝ) ^ 2) + 2 ≤
            2 * (4 * (H : ℝ) ^ 2 /
              ((N : ℝ) * (l : ℝ))) + 2 := by gcongr
        _ = 8 * (H : ℝ) ^ 2 / ((N : ℝ) * (l : ℝ)) + 2 := by ring

private lemma squareMoment_sum_real_le
    {N H : ℕ} (hN : 0 < N) (hHN : H ≤ N) :
    ((∑ l ∈ Finset.Icc 1 (H ^ 2 / N),
        (squareMomentSide N H l) ^ 2 : ℕ) : ℝ) ≤
      (8 * (H : ℝ) ^ 2 / (N : ℝ)) *
          (1 + Real.log (H ^ 2 / N : ℕ)) +
        2 * (H ^ 2 / N : ℕ) := by
  let L := H ^ 2 / N
  have hharm :
      (∑ l ∈ Finset.Icc 1 L, ((l : ℝ) : ℝ)⁻¹) ≤
        1 + Real.log (L : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using harmonic_le_one_add_log L
  rw [Nat.cast_sum]
  calc
    ∑ l ∈ Finset.Icc 1 (H ^ 2 / N),
        (((squareMomentSide N H l) ^ 2 : ℕ) : ℝ) ≤
        ∑ l ∈ Finset.Icc 1 (H ^ 2 / N),
          (8 * (H : ℝ) ^ 2 / ((N : ℝ) * (l : ℝ)) + 2) := by
      apply Finset.sum_le_sum
      intro l hl
      have hlI := Finset.mem_Icc.mp hl
      simpa only [Nat.cast_pow] using
        squareMomentSide_sq_real_le hN hHN hlI.1 hlI.2
    _ = (8 * (H : ℝ) ^ 2 / (N : ℝ)) *
          (∑ l ∈ Finset.Icc 1 L, ((l : ℝ) : ℝ)⁻¹) + 2 * L := by
      dsimp only [L]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        have hlpos : (0 : ℝ) < l := by
          exact_mod_cast (Finset.mem_Icc.mp hl).1
        field_simp
      · simp [Nat.card_Icc, mul_comm]
    _ ≤ (8 * (H : ℝ) ^ 2 / (N : ℝ)) *
          (1 + Real.log (L : ℝ)) + 2 * L := by
      gcongr
    _ = (8 * (H : ℝ) ^ 2 / (N : ℝ)) *
          (1 + Real.log (H ^ 2 / N : ℕ)) +
        2 * (H ^ 2 / N : ℕ) := by rfl

private lemma firstMomentTriples_card_real_le
    {N H : ℕ} (hN : 0 < N) (hHN : H ≤ N) :
    ((firstMomentTriples N N (N - H)).card : ℝ) ≤
      (8 * (H : ℝ) ^ 2 / (N : ℝ)) *
          (1 + Real.log (H ^ 2 / N : ℕ)) +
        2 * (H ^ 2 / N : ℕ) := by
  have hnat := firstMomentTriples_card_le_squareMoment_sum hN hHN
  have hcast : ((firstMomentTriples N N (N - H)).card : ℝ) ≤
      ((∑ l ∈ Finset.Icc 1 (H ^ 2 / N),
        (squareMomentSide N H l) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact hcast.trans (squareMoment_sum_real_le hN hHN)

private noncomputable def firstMomentRealBound (N H : ℕ) : ℝ :=
  (8 * (H : ℝ) ^ 2 / (N : ℝ)) *
      (1 + Real.log (H ^ 2 / N : ℕ)) +
    2 * (H ^ 2 / N : ℕ)

private lemma firstMomentRealBound_nonneg (N H : ℕ) :
    0 ≤ firstMomentRealBound N H := by
  unfold firstMomentRealBound
  positivity [Real.log_natCast_nonneg]

private lemma firstMomentTriples_card_real_le_bound
    {N H : ℕ} (hN : 0 < N) (hHN : H ≤ N) :
    ((firstMomentTriples N N (N - H)).card : ℝ) ≤
      firstMomentRealBound N H := by
  simpa only [firstMomentRealBound] using
    firstMomentTriples_card_real_le hN hHN

private def pairTriple (n x y : ℕ) : ℕ × (ℕ × ℕ) :=
  let g := x.gcd y
  let X₁ := x / g
  let X₂ := y / g
  (n / (X₁ * X₂), (X₁, X₂))

private lemma pairTriple_mem {N D n x y : ℕ} (hn : 0 < n)
    (hx : 0 < x) (hy : 0 < y) (hxy : x < y)
    (hxn : x ∣ n) (hyn : y ∣ n)
    (hD : y / x.gcd y ≤ D)
    (hclose : n * (y / x.gcd y) ≤ N * (x / x.gcd y)) :
    pairTriple n x y ∈ factorTriples N D n := by
  let g := x.gcd y
  let X₁ := x / g
  let X₂ := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hX₁ : 0 < X₁ := Nat.div_pos (Nat.gcd_le_left y hx) hg
  have hX₂ : 0 < X₂ := Nat.div_pos (Nat.gcd_le_right x hy) hg
  have hcop : X₁.Coprime X₂ := Nat.coprime_div_gcd_div_gcd hg
  have hX₁n : X₁ ∣ n := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y)).trans hxn
  have hX₂n : X₂ ∣ n := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y)).trans hyn
  have hprod : X₁ * X₂ ∣ n := hcop.mul_dvd_of_dvd_of_dvd hX₁n hX₂n
  have hprodpos : 0 < X₁ * X₂ := Nat.mul_pos hX₁ hX₂
  have hlpos : 0 < n / (X₁ * X₂) :=
    Nat.div_pos (Nat.le_of_dvd hn hprod) hprodpos
  have hXX : X₁ < X₂ :=
    (Nat.div_lt_div_right hg.ne' (Nat.gcd_dvd_left x y)
      (Nat.gcd_dvd_right x y)).mpr hxy
  rw [mem_factorTriples]
  refine ⟨hlpos, Nat.div_le_self n _, hX₁, ?_, hX₂, ?_, ?_, hXX, ?_⟩
  · exact hXX.le.trans hD
  · exact hD
  · simpa only [pairTriple, g, X₁, X₂, mul_assoc] using
      (Nat.div_mul_cancel hprod).symm
  · change n * (y / x.gcd y) ≤ N * (x / x.gcd y)
    exact hclose

private lemma pairTriple_injective_right {n x : ℕ} (hx : 0 < x) :
    Set.InjOn (pairTriple n x) (Set.Ioi 0) := by
  intro y hy z hz heq
  have hypos : 0 < y := hy
  have hzpos : 0 < z := hz
  let gy := x.gcd y
  let gz := x.gcd z
  let Xy₁ := x / gy
  let Xz₁ := x / gz
  let Xy₂ := y / gy
  let Xz₂ := z / gz
  have h₁ : Xy₁ = Xz₁ := congrArg (fun t ↦ t.2.1) heq
  have h₂ : Xy₂ = Xz₂ := congrArg (fun t ↦ t.2.2) heq
  have hgy : 0 < gy := Nat.gcd_pos_of_pos_left y hx
  have hgz : 0 < gz := Nat.gcd_pos_of_pos_left z hx
  have hX₁ : 0 < Xy₁ := Nat.div_pos (Nat.gcd_le_left y hx) hgy
  have hgeq : gy = gz := by
    apply Nat.mul_left_cancel hX₁
    calc
      Xy₁ * gy = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
      _ = Xz₁ * gz := (Nat.div_mul_cancel (Nat.gcd_dvd_left x z)).symm
      _ = Xy₁ * gz := by rw [h₁]
  calc
    y = Xy₂ * gy := (Nat.div_mul_cancel (Nat.gcd_dvd_right x y)).symm
    _ = Xz₂ * gz := by rw [h₂, hgeq]
    _ = z := Nat.div_mul_cancel (Nat.gcd_dvd_right x z)

private lemma card_le_kCount_add_one {N D n : ℕ} (S : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x < y →
      pairTriple n x y ∈ factorTriples N D n) :
    S.card ≤ kCount N D n + 1 := by
  classical
  by_cases hS : S.Nonempty
  · let x := S.min' hS
    have hxS : x ∈ S := S.min'_mem hS
    have hx : 0 < x := hpos x hxS
    have hmap : ∀ y ∈ S.erase x,
        pairTriple n x y ∈ factorTriples N D n := by
      intro y hy
      have hyS := Finset.mem_of_mem_erase hy
      have hyne := (Finset.mem_erase.mp hy).1
      apply hpair x hxS y hyS
      exact (S.min'_le y hyS).lt_of_ne (Ne.symm hyne)
    have hinj : Set.InjOn (pairTriple n x) (↑(S.erase x) : Set ℕ) := by
      apply (pairTriple_injective_right hx).mono
      intro y hy
      exact hpos y (Finset.mem_of_mem_erase hy)
    have hcard : (S.erase x).card ≤ (factorTriples N D n).card :=
      Finset.card_le_card_of_injOn (pairTriple n x) hmap hinj
    rw [Finset.card_erase_of_mem hxS] at hcard
    rw [kCount]
    omega
  · simp only [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS, kCount]

private lemma component_pairTriple_mem (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {α β d e c D : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α.Coprime β)
    (hsq : A.card * A.card < 2 * (α * α))
    (hd : 0 < d) (he : 0 < e) (hc : 0 < c)
    (hdfac : d = d.gcd α * d.gcd β)
    (hefac : e = e.gcd α * e.gcd β)
    (hαd : α * d * c ∈ A) (hβd : β * d * c ∈ A)
    (hαe : α * e * c ∈ A) (hβe : β * e * c ∈ A)
    (hlt : d.gcd α < e.gcd α)
    (hD : e.gcd α / (d.gcd α).gcd (e.gcd α) ≤ D) :
    pairTriple α (d.gcd α) (e.gcd α) ∈
      factorTriples A.card D α := by
  let g := d.gcd e
  let d' := d / g
  let e' := e / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hd' : 0 < d' := Nat.div_pos (Nat.gcd_le_left e hd) hg
  have he' : 0 < e' := Nat.div_pos (Nat.gcd_le_right d he) hg
  have hcop : d'.Coprime e' := Nat.coprime_div_gcd_div_gcd hg
  have hdexpand : d' * (g * c) = d * c := by
    calc
      d' * (g * c) = (d' * g) * c := by simp only [mul_assoc]
      _ = d * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d e)]
  have heexpand : e' * (g * c) = e * c := by
    calc
      e' * (g * c) = (e' * g) * c := by simp only [mul_assoc]
      _ = e * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d e)]
  have hfac := factor_closeness_of_counterexample A hbad hα hβ hd' he'
    (Nat.mul_pos hg hc) hαβ hcop hsq
    (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact hαd)
    (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact hβd)
    (by rw [mul_assoc, heexpand, ← mul_assoc]; exact hαe)
    (by rw [mul_assoc, heexpand, ← mul_assoc]; exact hβe)
  have hdcomp : d'.gcd α = d.gcd α / (d.gcd α).gcd (e.gcd α) := by
    exact gcd_div_gcd_eq_component hαβ hd he hdfac hefac
  have hecomp : e'.gcd α = e.gcd α / (d.gcd α).gcd (e.gcd α) := by
    simpa only [e', g, Nat.gcd_comm e d,
      Nat.gcd_comm (e.gcd α) (d.gcd α)] using
      (gcd_div_gcd_eq_component hαβ he hd hefac hdfac)
  apply pairTriple_mem hα (Nat.gcd_pos_of_pos_left α hd)
    (Nat.gcd_pos_of_pos_left α he) hlt
    (Nat.gcd_dvd_right d α) (Nat.gcd_dvd_right e α) hD
  rw [← hdcomp, ← hecomp]
  exact hfac.2.2.2.1.le

private lemma representationCount_le_kCount (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {p α D : ℕ} (hp : p.Prime)
    (hα : 0 < α) (hαp : α < p)
    (hsqα : A.card * A.card < 2 * (α * α))
    (hsqβ : A.card * A.card < 2 * ((p - α) * (p - α)))
    (hDα : ∀ d ∈ normalize (representedMultipliers A α (p - α)),
      ∀ e ∈ normalize (representedMultipliers A α (p - α)),
        e.gcd α / (d.gcd α).gcd (e.gcd α) ≤ D)
    (hDβ : ∀ d ∈ normalize (representedMultipliers A α (p - α)),
      ∀ e ∈ normalize (representedMultipliers A α (p - α)),
        e.gcd (p - α) / (d.gcd (p - α)).gcd (e.gcd (p - α)) ≤ D) :
    representationCount A p α ≤
      (kCount A.card D α + 1) * (kCount A.card D (p - α) + 1) := by
  classical
  let β := p - α
  let R := representedMultipliers A α β
  let B := normalize R
  have hβ : 0 < β := Nat.sub_pos_of_lt hαp
  have hαβ : α.Coprime β := coprime_prime_sub hp hα hαp
  by_cases hR : R.Nonempty
  · have hR₀ : 0 ∉ R := representedMultipliers_nonzero hα
    let c := R.gcd id
    have hc : 0 < c := gcd_pos R hR₀ hR
    have hrepresented : ∀ {d}, d ∈ B →
        0 < d ∧ α * d * c ∈ A ∧ β * d * c ∈ A := by
      intro d hd
      change d ∈ R.image (fun e ↦ e / R.gcd id) at hd
      obtain ⟨e, heR, rfl⟩ := Finset.mem_image.mp hd
      have he := (mem_representedMultipliers hα).mp heR
      have hce : R.gcd id ∣ e := Finset.gcd_dvd heR
      have heq : e / R.gcd id * R.gcd id = e := Nat.div_mul_cancel hce
      refine ⟨Nat.div_pos (Nat.le_of_dvd he.1 hce) hc, ?_, ?_⟩
      · change α * (e / R.gcd id) * R.gcd id ∈ A
        rw [mul_assoc, heq]
        exact he.2.1
      · change β * (e / R.gcd id) * R.gcd id ∈ A
        rw [mul_assoc, heq]
        exact he.2.2
    have hdvd : ∀ d ∈ B, d ∣ α * β := by
      exact normalize_represented_dvd_product A hbad hα hβ hαβ hsqα hR
    have hfac : ∀ d ∈ B, d = d.gcd α * d.gcd β := by
      intro d hd
      exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hαβ).mpr
        (hdvd d hd)).symm
    let U := B.image fun d ↦ d.gcd α
    have hU : U.card ≤ kCount A.card D α + 1 := by
      apply card_le_kCount_add_one U
      · intro u hu
        obtain ⟨d, hdB, rfl⟩ := Finset.mem_image.mp hu
        exact Nat.gcd_pos_of_pos_left α (hrepresented hdB).1
      · intro u hu v hv huv
        obtain ⟨d, hdB, hdu⟩ := Finset.mem_image.mp hu
        obtain ⟨e, heB, hev⟩ := Finset.mem_image.mp hv
        subst u
        subst v
        apply component_pairTriple_mem A hbad hα hβ hαβ hsqα
          (hrepresented hdB).1 (hrepresented heB).1 hc
          (hfac d hdB) (hfac e heB)
          (hrepresented hdB).2.1 (hrepresented hdB).2.2
          (hrepresented heB).2.1 (hrepresented heB).2.2 huv
        simpa only [β] using hDα d hdB e heB
    have hfiber : ∀ u ∈ U,
        (B.filter fun d ↦ d.gcd α = u).card ≤
          kCount A.card D β + 1 := by
      intro u hu
      let T := B.filter fun d ↦ d.gcd α = u
      let V := T.image fun d ↦ d.gcd β
      have hTV : T.card = V.card := by
        change T.card = (T.image fun d ↦ d.gcd β).card
        rw [Finset.card_image_of_injOn]
        intro d hdT e heT hde
        have hdcomp := (Finset.mem_filter.mp hdT).2
        have hecomp := (Finset.mem_filter.mp heT).2
        change d.gcd β = e.gcd β at hde
        calc
          d = d.gcd α * d.gcd β := hfac d (Finset.mem_filter.mp hdT).1
          _ = e.gcd α * e.gcd β := by rw [hdcomp, hecomp, hde]
          _ = e := (hfac e (Finset.mem_filter.mp heT).1).symm
      rw [hTV]
      apply card_le_kCount_add_one V
      · intro v hv
        obtain ⟨d, hdT, rfl⟩ := Finset.mem_image.mp hv
        exact Nat.gcd_pos_of_pos_left β
          (hrepresented (Finset.mem_filter.mp hdT).1).1
      · intro v hv w hw hvw
        obtain ⟨d, hdT, hdv⟩ := Finset.mem_image.mp hv
        obtain ⟨e, heT, hew⟩ := Finset.mem_image.mp hw
        have hdB := (Finset.mem_filter.mp hdT).1
        have heB := (Finset.mem_filter.mp heT).1
        subst v
        subst w
        apply component_pairTriple_mem A hbad hβ hα hαβ.symm hsqβ
          (hrepresented hdB).1 (hrepresented heB).1 hc
          (by simpa only [mul_comm] using hfac d hdB)
          (by simpa only [mul_comm] using hfac e heB)
          (hrepresented hdB).2.2 (hrepresented hdB).2.1
          (hrepresented heB).2.2 (hrepresented heB).2.1 hvw
        simpa only [β] using hDβ d hdB e heB
    have hcardB : B.card ≤
        (kCount A.card D α + 1) * (kCount A.card D β + 1) := by
      calc
        B.card = ∑ u ∈ U, (B.filter fun d ↦ d.gcd α = u).card :=
          Finset.card_eq_sum_card_image (fun d ↦ d.gcd α) B
        _ ≤ ∑ _u ∈ U, (kCount A.card D β + 1) :=
          Finset.sum_le_sum hfiber
        _ = U.card * (kCount A.card D β + 1) := by
          exact Finset.sum_const_nat fun _ _ ↦ rfl
        _ ≤ (kCount A.card D α + 1) *
            (kCount A.card D β + 1) :=
          Nat.mul_le_mul_right _ hU
    change R.card ≤ _
    rw [← normalize_card R]
    simpa only [B, β] using hcardB
  · simp only [Finset.not_nonempty_iff_eq_empty] at hR
    simp [representationCount, R, β, hR]

private def reducedPairs (A : Finset ℕ) (p α : ℕ) : Finset (ℕ × ℕ) :=
  let B := normalize (representedMultipliers A α (p - α))
  (B ×ˢ B).image fun de ↦
    (de.1 / de.1.gcd de.2, de.2 / de.1.gcd de.2)

private def globalReducedPairs (A : Finset ℕ) (G : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (2 * A.card - 2 * G) (2 * A.card - G)).filter Nat.Prime).biUnion
    fun p ↦ (Finset.Icc ((p + 1) / 2) A.card).biUnion fun α ↦
      reducedPairs A p α

private def globalD (A : Finset ℕ) (G : ℕ) : ℕ :=
  (globalReducedPairs A G).sup fun de ↦ max de.1 de.2

private lemma reducedPair_mem_global {A : Finset ℕ} {G p α d e : ℕ}
    (hpwin : p ∈ Finset.Icc (2 * A.card - 2 * G) (2 * A.card - G))
    (hp : p.Prime) (hα : α ∈ Finset.Icc ((p + 1) / 2) A.card)
    (hd : d ∈ normalize (representedMultipliers A α (p - α)))
    (he : e ∈ normalize (representedMultipliers A α (p - α))) :
    (d / d.gcd e, e / d.gcd e) ∈ globalReducedPairs A G := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨hpwin, hp⟩, ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨α, hα, ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨(d, e), Finset.mem_product.mpr ⟨hd, he⟩, rfl⟩

private lemma pair_right_le_globalD {A : Finset ℕ} {G : ℕ} {de : ℕ × ℕ}
    (hde : de ∈ globalReducedPairs A G) : de.2 ≤ globalD A G := by
  exact le_max_right de.1 de.2 |>.trans
    (Finset.le_sup (f := fun de : ℕ × ℕ ↦ max de.1 de.2) hde)

private lemma component_div_le_div_gcd {α β d e : ℕ}
    (hαβ : α.Coprime β) (hd : 0 < d) (he : 0 < e)
    (hdfac : d = d.gcd α * d.gcd β)
    (hefac : e = e.gcd α * e.gcd β) :
    e.gcd α / (d.gcd α).gcd (e.gcd α) ≤ e / d.gcd e := by
  have hcomp : (e / d.gcd e).gcd α =
      e.gcd α / (d.gcd α).gcd (e.gcd α) := by
    simpa only [Nat.gcd_comm e d, Nat.gcd_comm (e.gcd α) (d.gcd α)] using
      (gcd_div_gcd_eq_component hαβ he hd hefac hdfac)
  rw [← hcomp]
  exact Nat.gcd_le_left α (Nat.div_pos
    (Nat.gcd_le_right d he) (Nat.gcd_pos_of_pos_left e hd))

private lemma component_le_globalD (A : Finset ℕ) (G : ℕ)
    (hbad : ¬ GrahamBound A) {p α d e : ℕ}
    (hpwin : p ∈ Finset.Icc (2 * A.card - 2 * G) (2 * A.card - G))
    (hp : p.Prime) (hαJ : α ∈ Finset.Icc ((p + 1) / 2) A.card)
    (hαpos : 0 < α) (hαp : α < p)
    (hsq : A.card * A.card < 2 * (α * α))
    (hd : d ∈ normalize (representedMultipliers A α (p - α)))
    (he : e ∈ normalize (representedMultipliers A α (p - α))) :
    e.gcd α / (d.gcd α).gcd (e.gcd α) ≤ globalD A G := by
  let R := representedMultipliers A α (p - α)
  let B := normalize R
  have hβ : 0 < p - α := Nat.sub_pos_of_lt hαp
  have hαβ : α.Coprime (p - α) := coprime_prime_sub hp hαpos hαp
  have hR : R.Nonempty := by
    change d ∈ R.image (fun x ↦ x / R.gcd id) at hd
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hd
    exact ⟨x, hx⟩
  have hdvd : ∀ x ∈ B, x ∣ α * (p - α) :=
    normalize_represented_dvd_product A hbad hαpos hβ hαβ hsq hR
  have hfac : ∀ x ∈ B, x = x.gcd α * x.gcd (p - α) := by
    intro x hx
    exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hαβ).mpr
      (hdvd x hx)).symm
  have hfull : e / d.gcd e ≤ globalD A G :=
    pair_right_le_globalD (reducedPair_mem_global hpwin hp hαJ hd he)
  exact (component_div_le_div_gcd hαβ
    (Nat.pos_of_ne_zero fun hz ↦
      normalize_nonzero R (representedMultipliers_nonzero hαpos) (hz ▸ hd))
    (Nat.pos_of_ne_zero fun hz ↦
      normalize_nonzero R (representedMultipliers_nonzero hαpos) (hz ▸ he))
    (hfac d hd) (hfac e he)).trans hfull

private lemma complementary_component_le_globalD (A : Finset ℕ) (G : ℕ)
    (hbad : ¬ GrahamBound A) {p α d e : ℕ}
    (hpwin : p ∈ Finset.Icc (2 * A.card - 2 * G) (2 * A.card - G))
    (hp : p.Prime) (hαJ : α ∈ Finset.Icc ((p + 1) / 2) A.card)
    (hαpos : 0 < α) (hαp : α < p)
    (hsq : A.card * A.card < 2 * (α * α))
    (hd : d ∈ normalize (representedMultipliers A α (p - α)))
    (he : e ∈ normalize (representedMultipliers A α (p - α))) :
    e.gcd (p - α) / (d.gcd (p - α)).gcd (e.gcd (p - α)) ≤ globalD A G := by
  let R := representedMultipliers A α (p - α)
  let B := normalize R
  have hβ : 0 < p - α := Nat.sub_pos_of_lt hαp
  have hαβ : α.Coprime (p - α) := coprime_prime_sub hp hαpos hαp
  have hR : R.Nonempty := by
    change d ∈ R.image (fun x ↦ x / R.gcd id) at hd
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hd
    exact ⟨x, hx⟩
  have hdvd : ∀ x ∈ B, x ∣ α * (p - α) :=
    normalize_represented_dvd_product A hbad hαpos hβ hαβ hsq hR
  have hfac : ∀ x ∈ B, x = x.gcd α * x.gcd (p - α) := by
    intro x hx
    exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hαβ).mpr
      (hdvd x hx)).symm
  have hfull : e / d.gcd e ≤ globalD A G :=
    pair_right_le_globalD (reducedPair_mem_global hpwin hp hαJ hd he)
  exact (component_div_le_div_gcd hαβ.symm
    (Nat.pos_of_ne_zero fun hz ↦
      normalize_nonzero R (representedMultipliers_nonzero hαpos) (hz ▸ hd))
    (Nat.pos_of_ne_zero fun hz ↦
      normalize_nonzero R (representedMultipliers_nonzero hαpos) (hz ▸ he))
    (by simpa only [mul_comm] using hfac d hd)
    (by simpa only [mul_comm] using hfac e he)).trans hfull

private lemma representationCount_le_globalD (A : Finset ℕ) (G : ℕ)
    (hbad : ¬ GrahamBound A) {p α : ℕ}
    (hpwin : p ∈ Finset.Icc (2 * A.card - 2 * G) (2 * A.card - G))
    (hp : p.Prime) (hαJ : α ∈ Finset.Icc ((p + 1) / 2) A.card)
    (hαpos : 0 < α) (hαp : α < p)
    (hsqα : A.card * A.card < 2 * (α * α))
    (hsqβ : A.card * A.card < 2 * ((p - α) * (p - α))) :
    representationCount A p α ≤
      (kCount A.card (globalD A G) α + 1) *
        (kCount A.card (globalD A G) (p - α) + 1) := by
  apply representationCount_le_kCount A hbad hp hαpos hαp hsqα hsqβ
  · intro d hd e he
    exact component_le_globalD A G hbad hpwin hp hαJ hαpos hαp hsqα hd he
  · intro d hd e he
    exact complementary_component_le_globalD A G hbad hpwin hp hαJ
      hαpos hαp hsqα hd he

private lemma representationCount_sub_one_le_kCounts (A : Finset ℕ) (G : ℕ)
    (hbad : ¬GrahamBound A) {p α : ℕ}
    (hpwin : p ∈ Finset.Icc (2 * A.card - 2 * G) (2 * A.card - G))
    (hp : p.Prime) (hαJ : α ∈ Finset.Icc ((p + 1) / 2) A.card)
    (hαpos : 0 < α) (hαp : α < p)
    (hsqα : A.card * A.card < 2 * (α * α))
    (hsqβ : A.card * A.card < 2 * ((p - α) * (p - α))) :
    representationCount A p α - 1 ≤
      kCount A.card (globalD A G) α +
        kCount A.card (globalD A G) (p - α) +
          kCount A.card (globalD A G) α *
            kCount A.card (globalD A G) (p - α) := by
  let x := kCount A.card (globalD A G) α
  let y := kCount A.card (globalD A G) (p - α)
  have h : representationCount A p α ≤ (x + 1) * (y + 1) :=
    representationCount_le_globalD A G hbad hpwin hp hαJ
    hαpos hαp hsqα hsqβ
  have hexpand : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
  calc
    representationCount A p α - 1 ≤ (x + 1) * (y + 1) - 1 :=
      Nat.sub_le_sub_right h 1
    _ = x * y + x + y := by rw [hexpand]; omega
    _ = x + y + x * y := by ac_rfl

private lemma complement_square_lt_of_analytic_window {N G p α : ℕ}
    (hG : 0 < G) (hGN : 10 * G ≤ N)
    (hpwin : p ∈ Finset.Icc (2 * N - 2 * G) (2 * N - G))
    (hαJ : α ∈ Finset.Icc ((p + 1) / 2) N) :
    N * N < 2 * ((p - α) * (p - α)) := by
  have h2G : 2 * G ≤ N := by omega
  have hsplit : N - 2 * G + 2 * G = N := Nat.sub_add_cancel h2G
  have hβlower : N - 2 * G ≤ p - α := by
    have hp := (Finset.mem_Icc.mp hpwin).1
    have hα := (Finset.mem_Icc.mp hαJ).2
    omega
  have hbase : N * N < 2 * ((N - 2 * G) * (N - 2 * G)) := by
    nlinarith [sq_nonneg ((N : ℤ) - 4 * G)]
  exact hbase.trans_le (Nat.mul_le_mul_left 2 (Nat.mul_self_le_mul_self hβlower))

private def kUpperAt (N D p α : ℕ) : ℕ :=
  kCount N D α + kCount N D (p - α) +
    kCount N D α * kCount N D (p - α)

private def collisionExcess (A : Finset ℕ) (p : ℕ) : ℕ :=
  ((Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
    2 ≤ representationCount A p α).sum fun α ↦
      representationCount A p α - 1

private lemma sum_Icc_eq_sum_J_add_reflection {M : Type*}
    [AddCommMonoid M] {N p : ℕ} (hp : p.Prime) (hpN : N < p)
    (hp2 : 2 < p)
    (f : ℕ → M) :
    (Finset.Icc ((p + 1) / 2) N).sum (fun α ↦ f α + f (p - α)) =
      (Finset.Icc (p - N) N).sum f := by
  classical
  let J := Finset.Icc ((p + 1) / 2) N
  let H := Finset.Icc (p - N) (p - ((p + 1) / 2))
  let I := Finset.Icc (p - N) N
  have hpne : p ≠ 2 := by omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hpne
  have hinj : Set.InjOn (fun α : ℕ ↦ p - α) (↑J : Set ℕ) := by
    intro α hα β hβ hab
    change p - α = p - β at hab
    have hαp : α ≤ p := (Finset.mem_Icc.mp hα).2.trans hpN.le
    have hβp : β ≤ p := (Finset.mem_Icc.mp hβ).2.trans hpN.le
    have hsum : p - α + α = p - α + β := by
      calc
        p - α + α = p := Nat.sub_add_cancel hαp
        _ = p - β + β := (Nat.sub_add_cancel hβp).symm
        _ = p - α + β := by rw [hab]
    exact Nat.add_left_cancel hsum
  have himage : J.image (fun α : ℕ ↦ p - α) = H := by
    ext β
    constructor
    · intro hβ
      obtain ⟨α, hαJ, rfl⟩ := Finset.mem_image.mp hβ
      have hα := Finset.mem_Icc.mp hαJ
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le_sub_left hα.1 p⟩
    · intro hβ
      have hβI := Finset.mem_Icc.mp hβ
      have hβp : β ≤ p := hβI.2.trans (Nat.sub_le p _)
      apply Finset.mem_image.mpr
      refine ⟨p - β, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.sub_sub_self hβp⟩
      · omega
      · omega
  have hreflect : J.sum (fun α ↦ f (p - α)) = H.sum f := by
    rw [← himage]
    exact (Finset.sum_image hinj).symm
  have hdisj : Disjoint H J := by
    rw [Finset.disjoint_left]
    intro n hnH hnJ
    have hh := Finset.mem_Icc.mp hnH
    have hj := Finset.mem_Icc.mp hnJ
    omega
  have hunion : H ∪ J = I := by
    ext n
    simp only [H, J, I, Finset.mem_union, Finset.mem_Icc]
    omega
  calc
    J.sum (fun α ↦ f α + f (p - α)) =
        J.sum f + J.sum (fun α ↦ f (p - α)) := Finset.sum_add_distrib
    _ = H.sum f + J.sum f := by rw [hreflect, add_comm]
    _ = (H ∪ J).sum f := (Finset.sum_union hdisj).symm
    _ = I.sum f := by rw [hunion]

private lemma collisionExcess_le_sum_kUpper (A : Finset ℕ) (G : ℕ)
    (hbad : ¬GrahamBound A) (hG : 0 < G) (hGN : 10 * G ≤ A.card)
    {p : ℕ} (hpwin : p ∈ Finset.Icc
      (2 * A.card - 2 * G) (2 * A.card - G)) (hp : p.Prime) :
    collisionExcess A p ≤
      (Finset.Icc ((p + 1) / 2) A.card).sum fun α ↦
        kUpperAt A.card (globalD A G) p α := by
  let J := Finset.Icc ((p + 1) / 2) A.card
  let M := J.filter fun α ↦ 2 ≤ representationCount A p α
  have hsmall : 4 * G ≤ A.card := by omega
  have hpN : A.card < p := by
    have hlo := (Finset.mem_Icc.mp hpwin).1
    omega
  have hpoint : ∀ α ∈ M, representationCount A p α - 1 ≤
      kUpperAt A.card (globalD A G) p α := by
    intro α hαM
    have hαJ := (Finset.mem_filter.mp hαM).1
    have hαN := (Finset.mem_Icc.mp hαJ).2
    have hα : 0 < α := by
      have hlo := (Finset.mem_Icc.mp hαJ).1
      have hp2 := hp.two_le
      have hhalf : 0 < (p + 1) / 2 := Nat.div_pos (by omega) (by norm_num)
      omega
    have hαp : α < p := hαN.trans_lt hpN
    have hsqα : A.card * A.card < 2 * (α * α) := by
      have hGN' : G ≤ A.card := by omega
      have hsub : A.card - G + G = A.card := Nat.sub_add_cancel hGN'
      have halower : A.card - G ≤ α := by
        have hplower := (Finset.mem_Icc.mp hpwin).1
        have hαlower := (Finset.mem_Icc.mp hαJ).1
        omega
      have hthree : 3 * G ≤ A.card - G := by omega
      nlinarith [sq_nonneg (((A.card - G : ℕ) : ℤ) - 3 * G),
        sq_nonneg ((α : ℤ) - (A.card - G))]
    have hsqβ := complement_square_lt_of_analytic_window hG hGN hpwin hαJ
    exact representationCount_sub_one_le_kCounts A G hbad hpwin hp hαJ
      hα hαp hsqα hsqβ
  change M.sum (fun α ↦ representationCount A p α - 1) ≤ _
  calc
    M.sum (fun α ↦ representationCount A p α - 1) ≤
        M.sum (fun α ↦ kUpperAt A.card (globalD A G) p α) := by
      exact Finset.sum_le_sum hpoint
    _ ≤ J.sum (fun α ↦ kUpperAt A.card (globalD A G) p α) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ Nat.zero_le _)

private lemma collisionExcess_le_upper_split (A : Finset ℕ) (G : ℕ)
    (hbad : ¬GrahamBound A) (hG : 0 < G) (hGN : 10 * G ≤ A.card)
    {p : ℕ} (hpwin : p ∈ Finset.Icc
      (2 * A.card - 2 * G) (2 * A.card - G)) (hp : p.Prime) :
    collisionExcess A p ≤
      (Finset.Icc (p - A.card) A.card).sum
          (kCount A.card (globalD A G)) +
        (Finset.Icc ((p + 1) / 2) A.card).sum (fun α ↦
          kCount A.card (globalD A G) α *
            kCount A.card (globalD A G) (p - α)) := by
  have hpN : A.card < p := by
    have hlo := (Finset.mem_Icc.mp hpwin).1
    omega
  have hp2 : 2 < p := by
    have hN : 10 ≤ A.card := by nlinarith
    omega
  refine (collisionExcess_le_sum_kUpper A G hbad hG hGN hpwin hp).trans_eq ?_
  rw [← sum_Icc_eq_sum_J_add_reflection hp hpN hp2
    (kCount A.card (globalD A G))]
  simp only [kUpperAt, Finset.sum_add_distrib]

private def primeWindow (N G : ℕ) : Finset ℕ :=
  (Finset.Icc (2 * N - 2 * G) (2 * N - G)).filter Nat.Prime

private def totalCollisionExcess (A : Finset ℕ) (G : ℕ) : ℕ :=
  (primeWindow A.card G).sum (collisionExcess A)

private def basicPrimeCollisionLower (N G : ℕ) : ℕ :=
  (primeWindow N G).sum fun p ↦
    ((Finset.Icc (p - N) N).filter Nat.Prime).card

private lemma real_mul_le_basicPrimeCollisionLower
    {N G : ℕ} {RP RQ : ℝ} (hRQ : 0 ≤ RQ)
    (hP : RP ≤ ((primeWindow N G).card : ℝ))
    (hQ : ∀ p ∈ primeWindow N G,
      RQ ≤ (((Finset.Icc (p - N) N).filter Nat.Prime).card : ℝ)) :
    RP * RQ ≤ (basicPrimeCollisionLower N G : ℝ) := by
  unfold basicPrimeCollisionLower
  calc
    RP * RQ ≤ ((primeWindow N G).card : ℝ) * RQ :=
      mul_le_mul_of_nonneg_right hP hRQ
    _ = ∑ _p ∈ primeWindow N G, RQ := by simp
    _ ≤ ∑ p ∈ primeWindow N G,
        (((Finset.Icc (p - N) N).filter Nat.Prime).card : ℝ) := by
      exact Finset.sum_le_sum hQ
    _ = ((∑ p ∈ primeWindow N G,
        ((Finset.Icc (p - N) N).filter Nat.Prime).card : ℕ) : ℝ) := by
      simp

private def totalLinearUpper (N G D : ℕ) : ℕ :=
  (primeWindow N G).sum fun p ↦
    (Finset.Icc (p - N) N).sum (kCount N D)

private def totalBilinearUpper (N G D : ℕ) : ℕ :=
  (primeWindow N G).sum fun p ↦
    (Finset.Icc ((p + 1) / 2) N).sum fun α ↦
      kCount N D α * kCount N D (p - α)

private def bilinearTuples (N G D : ℕ) :
    Finset ((p : ℕ) × ((α : ℕ) ×
      ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))) :=
  (primeWindow N G).sigma fun p ↦
    (Finset.Icc ((p + 1) / 2) N).sigma fun α ↦
      factorTriples N D α ×ˢ factorTriples N D (p - α)

private lemma totalBilinearUpper_eq_card_bilinearTuples
    (N G D : ℕ) :
    totalBilinearUpper N G D = (bilinearTuples N G D).card := by
  simp only [totalBilinearUpper, bilinearTuples, Finset.card_sigma,
    Finset.card_product, kCount]

private def factorValue (t : ℕ × (ℕ × ℕ)) : ℕ :=
  t.1 * t.2.1 * t.2.2

private def factorParameters (N D : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  (Finset.Icc 1 N ×ˢ (Finset.Icc 1 D ×ˢ Finset.Icc 1 D)).filter fun t ↦
    t.2.1 < t.2.2 ∧ factorValue t ≤ N ∧
      factorValue t * t.2.2 ≤ N * t.2.1

private lemma mem_factorParameters {N D l X₁ X₂ : ℕ} :
    (l, (X₁, X₂)) ∈ factorParameters N D ↔
      1 ≤ l ∧ l ≤ N ∧ 1 ≤ X₁ ∧ X₁ ≤ D ∧
        1 ≤ X₂ ∧ X₂ ≤ D ∧ X₁ < X₂ ∧
        l * X₁ * X₂ ≤ N ∧
        (l * X₁ * X₂) * X₂ ≤ N * X₁ := by
  rw [factorParameters, Finset.mem_filter, Finset.mem_product,
    Finset.mem_product]
  simp only [Finset.mem_Icc, factorValue]
  tauto

private lemma factorTriple_mem_factorParameters
    {N D n : ℕ} {t : ℕ × (ℕ × ℕ)}
    (ht : t ∈ factorTriples N D n) :
    t ∈ factorParameters N D ∧ factorValue t = n := by
  rcases t with ⟨l, X₁, X₂⟩
  have h := mem_factorTriples.mp ht
  have hX₂pos : 0 < X₂ := by omega
  have hvalueLe : l * X₁ * X₂ ≤ N := by
    apply Nat.le_of_mul_le_mul_right (c := X₂) ?_ hX₂pos
    calc
      (l * X₁ * X₂) * X₂ = n * X₂ := by rw [h.2.2.2.2.2.2.1]
      _ ≤ N * X₁ := h.2.2.2.2.2.2.2.2
      _ ≤ N * X₂ := Nat.mul_le_mul_left N (Nat.le_of_lt h.2.2.2.2.2.2.2.1)
  constructor
  · apply mem_factorParameters.mpr
    exact ⟨h.1, h.2.1.trans (h.2.2.2.2.2.2.1.symm ▸ hvalueLe),
      h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, hvalueLe, by
        simpa only [h.2.2.2.2.2.2.1] using h.2.2.2.2.2.2.2.2⟩
  · exact h.2.2.2.2.2.2.1.symm

private lemma factorValue_le_of_mem_factorParameters
    {N D : ℕ} {t : ℕ × (ℕ × ℕ)}
    (ht : t ∈ factorParameters N D) : factorValue t ≤ N := by
  exact (Finset.mem_filter.mp ht).2.2.1

private lemma factorParameter_mem_factorTriple
    {N D : ℕ} {t : ℕ × (ℕ × ℕ)}
    (ht : t ∈ factorParameters N D) :
    t ∈ factorTriples N D (factorValue t) := by
  rcases t with ⟨l, X₁, X₂⟩
  have h := mem_factorParameters.mp ht
  have hX₁pos : 0 < X₁ := by omega
  have hX₂pos : 0 < X₂ := by omega
  have hlvalue : l ≤ l * X₁ * X₂ := by
    calc
      l ≤ l * (X₁ * X₂) :=
        Nat.le_mul_of_pos_right l (Nat.mul_pos hX₁pos hX₂pos)
      _ = l * X₁ * X₂ := by ring
  apply mem_factorTriples.mpr
  simp only [factorValue]
  exact ⟨h.1,
    hlvalue,
    h.2.2.1,
    h.2.2.2.1,
    h.2.2.2.2.1,
    h.2.2.2.2.2.1,
    trivial, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

private lemma factorValue_pos_of_mem_factorTriples
    {N D n : ℕ} {t : ℕ × (ℕ × ℕ)}
    (ht : t ∈ factorTriples N D n) : 0 < factorValue t := by
  rcases t with ⟨l, X₁, X₂⟩
  have h := mem_factorTriples.mp ht
  simp only [factorValue]
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

private def bilinearParameterPairs (N G D : ℕ) :
    Finset ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :=
  (factorParameters N D ×ˢ factorParameters N D).filter fun ts ↦
    let α := factorValue ts.1
    let β := factorValue ts.2
    let p := α + β
    p ∈ primeWindow N G ∧ (p + 1) / 2 ≤ α

private def highFactorParameters (N G D : ℕ) :
    Finset (ℕ × (ℕ × ℕ)) :=
  (factorParameters N D).filter fun t ↦ N - G ≤ factorValue t

private lemma highFactorParameters_card_le_firstMomentTriples
    {N G D : ℕ} (hN : 0 < N) :
    (highFactorParameters N G D).card ≤
      (firstMomentTriples N D (N - G)).card := by
  apply Finset.card_le_card
  intro t ht
  rcases t with ⟨l, X₁, X₂⟩
  have hhigh := Finset.mem_filter.mp ht
  have htriple := factorParameter_mem_factorTriple hhigh.1
  have h := mem_factorTriples.mp htriple
  have hgap : N - factorValue (l, (X₁, X₂)) ≤ N - (N - G) := by
    have hnN := factorValue_le_of_mem_factorParameters hhigh.1
    omega
  have hgapSq : (N - factorValue (l, (X₁, X₂))) ^ 2 ≤
      (N - (N - G)) ^ 2 := pow_le_pow_left' hgap 2
  have hlcut : l ≤ (N - (N - G)) ^ 2 / N :=
    (factorTriple_multiplier_le_gap_sq_div hN htriple).trans
      (Nat.div_le_div_right hgapSq)
  apply mem_firstMomentTriples.mpr
  refine ⟨h.1, hlcut, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · simpa only [factorValue] using hhigh.2
  · simpa only [factorValue] using
      (factorValue_le_of_mem_factorParameters hhigh.1)
  · simpa only [factorValue] using h.2.2.2.2.2.2.2.2

private lemma bilinearParameterPairs_subset_high_product
    {N G D : ℕ} (hGN : 2 * G ≤ N) :
    bilinearParameterPairs N G D ⊆
      highFactorParameters N G D ×ˢ highFactorParameters N (2 * G) D := by
  rintro ⟨t₁, t₂⟩ hpair
  simp only [bilinearParameterPairs, Finset.mem_filter, Finset.mem_product] at hpair
  have hpwindow := (Finset.mem_filter.mp hpair.2.1).1
  have hplower := (Finset.mem_Icc.mp hpwindow).1
  have ht₁le := factorValue_le_of_mem_factorParameters hpair.1.1
  have ht₂le := factorValue_le_of_mem_factorParameters hpair.1.2
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨hpair.1.1, ?_⟩
    change N - G ≤ factorValue t₁
    omega
  · apply Finset.mem_filter.mpr
    refine ⟨hpair.1.2, ?_⟩
    change N - 2 * G ≤ factorValue t₂
    omega

private lemma totalBilinearUpper_le_parameterPairs (N G D : ℕ) :
    totalBilinearUpper N G D ≤
      (bilinearParameterPairs N G D).card := by
  rw [totalBilinearUpper_eq_card_bilinearTuples]
  let forgetValues :
      ((p : ℕ) × ((α : ℕ) ×
        ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))) →
        ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :=
    fun z ↦ z.2.2
  apply Finset.card_le_card_of_injOn
    (s := bilinearTuples N G D) (t := bilinearParameterPairs N G D)
    forgetValues
  · rintro ⟨p, α, t₁, t₂⟩ hz
    dsimp only [forgetValues]
    have hzmem : p ∈ primeWindow N G ∧
        α ∈ Finset.Icc ((p + 1) / 2) N ∧
        t₁ ∈ factorTriples N D α ∧ t₂ ∈ factorTriples N D (p - α) := by
      simpa only [Finset.mem_coe, bilinearTuples, Finset.mem_sigma,
        Finset.mem_product]
        using hz
    have ht₁ := factorTriple_mem_factorParameters hzmem.2.2.1
    have ht₂ := factorTriple_mem_factorParameters hzmem.2.2.2
    have hβpos : 0 < p - α := by
      rw [← ht₂.2]
      exact factorValue_pos_of_mem_factorTriples hzmem.2.2.2
    have hαp : α ≤ p := by omega
    have hpvalue : factorValue t₁ + factorValue t₂ = p := by
      rw [ht₁.2, ht₂.2]
      omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨ht₁.1, ht₂.1⟩, ?_⟩
    dsimp only
    constructor
    · simpa only [hpvalue] using hzmem.1
    · have hpsum : factorValue t₁ + factorValue t₂ = p := hpvalue
      have hαvalue : factorValue t₁ = α := ht₁.2
      have hsum : α + factorValue t₂ = p := by omega
      rw [hαvalue, hsum]
      exact (Finset.mem_Icc.mp hzmem.2.1).1
  · rintro ⟨p, α, t₁, t₂⟩ hz ⟨q, β, u₁, u₂⟩ hw heq
    dsimp only [forgetValues] at heq
    have hzmem : p ∈ primeWindow N G ∧
        α ∈ Finset.Icc ((p + 1) / 2) N ∧
        t₁ ∈ factorTriples N D α ∧ t₂ ∈ factorTriples N D (p - α) := by
      simpa only [Finset.mem_coe, bilinearTuples, Finset.mem_sigma,
        Finset.mem_product]
        using hz
    have hwmem : q ∈ primeWindow N G ∧
        β ∈ Finset.Icc ((q + 1) / 2) N ∧
        u₁ ∈ factorTriples N D β ∧ u₂ ∈ factorTriples N D (q - β) := by
      simpa only [Finset.mem_coe, bilinearTuples, Finset.mem_sigma,
        Finset.mem_product]
        using hw
    injection heq with ht₁u₁ ht₂u₂
    subst u₁
    subst u₂
    have hαeq : α = β := by
      have h₁ := (factorTriple_mem_factorParameters hzmem.2.2.1).2
      have h₂ := (factorTriple_mem_factorParameters hwmem.2.2.1).2
      omega
    subst β
    have hpq : p = q := by
      have h₁ := (factorTriple_mem_factorParameters hzmem.2.2.2).2
      have h₂ := (factorTriple_mem_factorParameters hwmem.2.2.2).2
      have hvpos : 0 < factorValue t₂ :=
        factorValue_pos_of_mem_factorTriples hzmem.2.2.2
      have hpα : α ≤ p := by omega
      have hqα : α ≤ q := by omega
      omega
    subst q
    rfl

private lemma totalBilinearUpper_le_firstMoment_product
    {N G D : ℕ} (hN : 0 < N) (hGN : 2 * G ≤ N) :
    totalBilinearUpper N G D ≤
      (firstMomentTriples N D (N - G)).card *
        (firstMomentTriples N D (N - 2 * G)).card := by
  calc
    totalBilinearUpper N G D ≤
        (bilinearParameterPairs N G D).card :=
      totalBilinearUpper_le_parameterPairs N G D
    _ ≤ (highFactorParameters N G D ×ˢ
          highFactorParameters N (2 * G) D).card :=
      Finset.card_le_card (bilinearParameterPairs_subset_high_product hGN)
    _ = (highFactorParameters N G D).card *
          (highFactorParameters N (2 * G) D).card := Finset.card_product _ _
    _ ≤ (firstMomentTriples N D (N - G)).card *
          (firstMomentTriples N D (N - 2 * G)).card := by
      exact Nat.mul_le_mul
        (highFactorParameters_card_le_firstMomentTriples
          (N := N) (G := G) (D := D) hN)
        (highFactorParameters_card_le_firstMomentTriples
          (N := N) (G := 2 * G) (D := D) hN)

private lemma totalLinearUpper_le_sum_firstMomentTriples
    {N G D : ℕ} (hN : 0 < N) :
    totalLinearUpper N G D ≤
      (primeWindow N G).sum fun p ↦
        (firstMomentTriples N D (p - N)).card := by
  unfold totalLinearUpper
  apply Finset.sum_le_sum
  intro p _hp
  exact sum_kCount_Icc_le_firstMomentTriples_card hN

private lemma totalLinearUpper_le_primeWindow_mul_firstMoment
    {N G D : ℕ} (hN : 0 < N) (hGN : 2 * G ≤ N) :
    totalLinearUpper N G D ≤
      (primeWindow N G).card *
        (firstMomentTriples N D (N - 2 * G)).card := by
  calc
    totalLinearUpper N G D ≤
        (primeWindow N G).sum fun p ↦
          (firstMomentTriples N D (p - N)).card :=
      totalLinearUpper_le_sum_firstMomentTriples hN
    _ ≤ (primeWindow N G).sum fun _p ↦
          (firstMomentTriples N D (N - 2 * G)).card := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.card_le_card
      apply firstMomentTriples_mono_lower
      have hpwindow := (Finset.mem_filter.mp hp).1
      have hplower := (Finset.mem_Icc.mp hpwindow).1
      omega
    _ = (primeWindow N G).card *
          (firstMomentTriples N D (N - 2 * G)).card := by
      simp

private lemma totalCollisionExcess_le_upper (A : Finset ℕ) (G : ℕ)
    (hbad : ¬GrahamBound A) (hG : 0 < G) (hGN : 10 * G ≤ A.card) :
    totalCollisionExcess A G ≤
      totalLinearUpper A.card G (globalD A G) +
        totalBilinearUpper A.card G (globalD A G) := by
  unfold totalCollisionExcess totalLinearUpper totalBilinearUpper
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  exact collisionExcess_le_upper_split A G hbad hG hGN
    (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

private lemma reducedPair_coordinates_lt_card (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {p α d e : ℕ}
    (hp : p.Prime) (hαpos : 0 < α) (hαp : α < p)
    (hsq : A.card * A.card < 2 * (α * α))
    (hd : d ∈ normalize (representedMultipliers A α (p - α)))
    (he : e ∈ normalize (representedMultipliers A α (p - α))) :
    d / d.gcd e < A.card ∧ e / d.gcd e < A.card := by
  let β := p - α
  let R := representedMultipliers A α β
  let B := normalize R
  have hβ : 0 < β := Nat.sub_pos_of_lt hαp
  have hαβ : α.Coprime β := coprime_prime_sub hp hαpos hαp
  have hR : R.Nonempty := by
    change d ∈ R.image (fun x ↦ x / R.gcd id) at hd
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hd
    exact ⟨x, hx⟩
  have hR₀ : 0 ∉ R := representedMultipliers_nonzero hαpos
  let c := R.gcd id
  have hc : 0 < c := gcd_pos R hR₀ hR
  have hrepresented : ∀ {x}, x ∈ B →
      0 < x ∧ α * x * c ∈ A ∧ β * x * c ∈ A := by
    intro x hx
    change x ∈ R.image (fun z ↦ z / R.gcd id) at hx
    obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hx
    have hz := (mem_representedMultipliers hαpos).mp hzR
    have hcz : R.gcd id ∣ z := Finset.gcd_dvd hzR
    have hzeq : z / R.gcd id * R.gcd id = z := Nat.div_mul_cancel hcz
    refine ⟨Nat.div_pos (Nat.le_of_dvd hz.1 hcz) hc, ?_, ?_⟩
    · change α * (z / R.gcd id) * R.gcd id ∈ A
      rw [mul_assoc, hzeq]
      exact hz.2.1
    · change β * (z / R.gcd id) * R.gcd id ∈ A
      rw [mul_assoc, hzeq]
      exact hz.2.2
  have hdpos := (hrepresented hd).1
  have hepos := (hrepresented he).1
  let g := d.gcd e
  let d' := d / g
  let e' := e / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hdpos
  have hd' : 0 < d' := Nat.div_pos (Nat.gcd_le_left e hdpos) hg
  have he' : 0 < e' := Nat.div_pos (Nat.gcd_le_right d hepos) hg
  have hcop : d'.Coprime e' := Nat.coprime_div_gcd_div_gcd hg
  have hdexpand : d' * (g * c) = d * c := by
    calc
      d' * (g * c) = (d' * g) * c := by simp only [mul_assoc]
      _ = d * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d e)]
  have heexpand : e' * (g * c) = e * c := by
    calc
      e' * (g * c) = (e' * g) * c := by simp only [mul_assoc]
      _ = e * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d e)]
  rcases factor_closeness_of_counterexample A hbad hαpos hβ hd' he'
      (Nat.mul_pos hg hc) hαβ hcop hsq
      (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact (hrepresented hd).2.1)
      (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact (hrepresented hd).2.2)
      (by rw [mul_assoc, heexpand, ← mul_assoc]; exact (hrepresented he).2.1)
      (by rw [mul_assoc, heexpand, ← mul_assoc]; exact (hrepresented he).2.2) with
    ⟨hdfac, hefac, hαde, hαed, hβde, hβed⟩
  have hdvd : ∀ x ∈ B, x ∣ α * β :=
    normalize_represented_dvd_product A hbad hαpos hβ hαβ hsq hR
  have hd'dvd : d' ∣ α * β :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d e)).trans (hdvd d hd)
  have he'dvd : e' ∣ α * β :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d e)).trans (hdvd e he)
  have hprodDvd : d' * e' ∣ α * β :=
    hcop.mul_dvd_of_dvd_of_dvd hd'dvd he'dvd
  have hprodLe : d' * e' ≤ α * β :=
    Nat.le_of_dvd (Nat.mul_pos hαpos hβ) hprodDvd
  have hprodLeft : α * β * d' < A.card * A.card * e' := by
    have hm := mul_lt_mul hαde hβde.le
      (Nat.mul_pos hβ (Nat.gcd_pos_of_pos_left β hd'))
      (Nat.zero_le (A.card * e'.gcd α))
    calc
      α * β * d' = α * β * (d'.gcd α * d'.gcd β) :=
        congrArg (fun x ↦ α * β * x) hdfac
      _ = (α * d'.gcd α) * (β * d'.gcd β) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ < (A.card * e'.gcd α) * (A.card * e'.gcd β) := hm
      _ = A.card * A.card * (e'.gcd α * e'.gcd β) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = A.card * A.card * e' :=
        congrArg (fun x ↦ A.card * A.card * x) hefac.symm
  have hprodRight : α * β * e' < A.card * A.card * d' := by
    have hm := mul_lt_mul hαed hβed.le
      (Nat.mul_pos hβ (Nat.gcd_pos_of_pos_left β he'))
      (Nat.zero_le (A.card * d'.gcd α))
    calc
      α * β * e' = α * β * (e'.gcd α * e'.gcd β) :=
        congrArg (fun x ↦ α * β * x) hefac
      _ = (α * e'.gcd α) * (β * e'.gcd β) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ < (A.card * d'.gcd α) * (A.card * d'.gcd β) := hm
      _ = A.card * A.card * (d'.gcd α * d'.gcd β) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = A.card * A.card * d' :=
        congrArg (fun x ↦ A.card * A.card * x) hdfac.symm
  change d' < A.card ∧ e' < A.card
  constructor
  · apply Nat.mul_self_lt_mul_self_iff.mp
    apply (Nat.mul_lt_mul_right he').mp
    have hle := Nat.mul_le_mul_right d' hprodLe
    have hle' : d' * d' * e' ≤ α * β * d' := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hle
    exact hle'.trans_lt hprodLeft
  · apply Nat.mul_self_lt_mul_self_iff.mp
    apply (Nat.mul_lt_mul_right hd').mp
    have hle := Nat.mul_le_mul_right e' hprodLe
    have hle' : e' * e' * d' ≤ α * β * e' := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hle
    exact hle'.trans_lt hprodRight

private lemma square_lt_of_window {N G p α : ℕ} (hG : 0 < G)
    (hsmall : 4 * G ≤ N)
    (hp : p ∈ Finset.Icc (2 * N - 2 * G) (2 * N - G))
    (hα : α ∈ Finset.Icc ((p + 1) / 2) N) :
    N * N < 2 * (α * α) := by
  obtain ⟨hplower, _hpupper⟩ := Finset.mem_Icc.mp hp
  obtain ⟨hαlower, _hαupper⟩ := Finset.mem_Icc.mp hα
  have hGN : G ≤ N := by omega
  have hsub : N - G + G = N := Nat.sub_add_cancel hGN
  have halower : N - G ≤ α := by omega
  have hthree : 3 * G ≤ N - G := by omega
  nlinarith [sq_nonneg ((N - G : ℤ) - 3 * G),
    sq_nonneg ((α : ℤ) - (N - G))]

private def primeFold (p q : ℕ) : ℕ := max q (p - q)

private lemma primeFold_injective_on_odd_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hr2 : 2 < r)
    (hqp : q ≤ p) (hrp : r ≤ p)
    (hfold : primeFold p q = primeFold p r) : q = r := by
  have hor : q = r ∨ q + r = p := by
    dsimp only [primeFold] at hfold
    by_cases hqside : q ≤ p - q
    · rw [max_eq_right hqside] at hfold
      by_cases hrside : r ≤ p - r
      · rw [max_eq_right hrside] at hfold
        left
        omega
      · rw [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hrside))] at hfold
        right
        omega
    · rw [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hqside))] at hfold
      by_cases hrside : r ≤ p - r
      · rw [max_eq_right hrside] at hfold
        right
        omega
      · rw [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hrside))] at hfold
        left
        exact hfold
  rcases hor with h | hsum
  · exact h
  · obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨kq, hkq⟩ := hq.odd_of_ne_two (by omega)
    obtain ⟨kr, hkr⟩ := hr.odd_of_ne_two (by omega)
    omega

private lemma primeFold_mem_J {N p q : ℕ} (hpN : N < p) (hpupper : p ≤ 2 * N)
    (hq : q ∈ Finset.Icc (p - N) N) :
    primeFold p q ∈ Finset.Icc ((p + 1) / 2) N := by
  obtain ⟨hqlower, hqupper⟩ := Finset.mem_Icc.mp hq
  have hqp : q ≤ p := hqupper.trans hpN.le
  have hsubupper : p - q ≤ N := by omega
  apply Finset.mem_Icc.mpr
  constructor
  · dsimp only [primeFold]
    omega
  · exact max_le hqupper hsubupper

private lemma representationCount_primeFold_eq_zero (A : Finset ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A)
    {p q : ℕ} (hq : q.Prime) (hqp : q ≤ p)
    (hlarge : A.card ≤ 2 * q) :
    representationCount A p (primeFold p q) = 0 := by
  rw [representationCount, Finset.card_eq_zero]
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨d, hd⟩
  have hαpos : 0 < primeFold p q :=
    lt_max_of_lt_left hq.pos
  have hdata := (mem_representedMultipliers hαpos).mp hd
  by_cases hside : q ≤ p - q
  · have hfold : primeFold p q = p - q := max_eq_right hside
    have hcomp : p - primeFold p q = q := by rw [hfold]; omega
    have hmem : q * d ∈ A := by simpa only [hcomp] using hdata.2.2
    exact (prime_not_dvd_of_card_le_two_mul A h₀ hgcd hbad hq hlarge hmem)
      (dvd_mul_right q d)
  · have hfold : primeFold p q = q :=
      max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hside))
    have hmem : q * d ∈ A := by simpa only [hfold] using hdata.2.1
    exact (prime_not_dvd_of_card_le_two_mul A h₀ hgcd hbad hq hlarge hmem)
      (dvd_mul_right q d)

private lemma primeInterval_card_le_zeroFibers (A : Finset ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A)
    {p : ℕ} (hp : p.Prime) (hpN : A.card < p) (hpupper : p < 2 * A.card)
    (hlower : ∀ q ∈ (Finset.Icc (p - A.card) A.card).filter Nat.Prime,
      A.card ≤ 2 * q)
    (hq2 : ∀ q ∈ (Finset.Icc (p - A.card) A.card).filter Nat.Prime,
      2 < q) :
    ((Finset.Icc (p - A.card) A.card).filter Nat.Prime).card ≤
      ((Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
        representationCount A p α = 0).card := by
  classical
  let Q := (Finset.Icc (p - A.card) A.card).filter Nat.Prime
  let Z := (Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
    representationCount A p α = 0
  apply Finset.card_le_card_of_injOn (primeFold p)
  · intro q hqQ
    have hqI := (Finset.mem_filter.mp hqQ).1
    have hqprime := (Finset.mem_filter.mp hqQ).2
    apply Finset.mem_filter.mpr
    refine ⟨primeFold_mem_J hpN hpupper.le hqI, ?_⟩
    exact representationCount_primeFold_eq_zero A h₀ hgcd hbad hqprime
      ((Finset.mem_Icc.mp hqI).2.trans hpN.le) (hlower q hqQ)
  · intro q hqQ r hrQ hfold
    have hqI := (Finset.mem_filter.mp hqQ).1
    have hrI := (Finset.mem_filter.mp hrQ).1
    exact primeFold_injective_on_odd_primes hp
      (Finset.mem_filter.mp hqQ).2 (Finset.mem_filter.mp hrQ).2
      (by omega) (hq2 q hqQ) (hq2 r hrQ)
      ((Finset.mem_Icc.mp hqI).2.trans hpN.le)
      ((Finset.mem_Icc.mp hrI).2.trans hpN.le) hfold

private lemma primeInterval_card_le_collisionExcess_of_window
    (A : Finset ℕ) (G : ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) (hbad : ¬GrahamBound A)
    (hG : 0 < G) (hGN : 10 * G ≤ A.card)
    {p : ℕ}
    (hpwin : p ∈ Finset.Icc (2 * A.card - 2 * G) (2 * A.card - G))
    (hp : p.Prime) :
    ((Finset.Icc (p - A.card) A.card).filter Nat.Prime).card ≤
      collisionExcess A p := by
  have hpN : A.card < p := by
    have hlo := (Finset.mem_Icc.mp hpwin).1
    omega
  have hpupper : p < 2 * A.card := by
    have hi := (Finset.mem_Icc.mp hpwin).2
    omega
  have hlower : ∀ q ∈
      (Finset.Icc (p - A.card) A.card).filter Nat.Prime,
      A.card ≤ 2 * q := by
    intro q hq
    have hqI := (Finset.mem_filter.mp hq).1
    have hqlo := (Finset.mem_Icc.mp hqI).1
    have hpLo := (Finset.mem_Icc.mp hpwin).1
    omega
  have hq2 : ∀ q ∈
      (Finset.Icc (p - A.card) A.card).filter Nat.Prime,
      2 < q := by
    intro q hq
    have hqI := (Finset.mem_filter.mp hq).1
    have hqlo := (Finset.mem_Icc.mp hqI).1
    have hpLo := (Finset.mem_Icc.mp hpwin).1
    omega
  have hzero := primeInterval_card_le_zeroFibers
    A h₀ hgcd hbad hp hpN hpupper hlower hq2
  have hexcess := zero_card_le_representation_excess
    A h₀ hgcd hbad hp hpN hpupper
  exact hzero.trans (by simpa only [collisionExcess] using hexcess)

private lemma basicPrimeCollisionLower_le_totalCollisionExcess
    (A : Finset ℕ) (G : ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) (hbad : ¬GrahamBound A)
    (hG : 0 < G) (hGN : 10 * G ≤ A.card) :
    basicPrimeCollisionLower A.card G ≤ totalCollisionExcess A G := by
  unfold basicPrimeCollisionLower totalCollisionExcess
  apply Finset.sum_le_sum
  intro p hp
  exact primeInterval_card_le_collisionExcess_of_window
    A G h₀ hgcd hbad hG hGN
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

private lemma globalD_le_card (A : Finset ℕ) (G : ℕ)
    (hbad : ¬ GrahamBound A) (hG : 0 < G) (hsmall : 4 * G ≤ A.card) :
    globalD A G ≤ A.card := by
  classical
  rw [globalD, Finset.sup_le_iff]
  intro de hde
  rw [globalReducedPairs] at hde
  obtain ⟨p, hpF, hde⟩ := Finset.mem_biUnion.mp hde
  obtain ⟨hpwin, hp⟩ := Finset.mem_filter.mp hpF
  obtain ⟨α, hαJ, hde⟩ := Finset.mem_biUnion.mp hde
  have hpwinFin : p ∈ Finset.Icc (2 * A.card - 2 * G) (2 * A.card - G) := hpwin
  have hαJFin : α ∈ Finset.Icc ((p + 1) / 2) A.card := hαJ
  obtain ⟨hplower, _hpupper⟩ := Finset.mem_Icc.mp hpwinFin
  obtain ⟨hαlower, hαupper⟩ := Finset.mem_Icc.mp hαJFin
  simp only [reducedPairs] at hde
  obtain ⟨⟨d, e⟩, hdeB, rfl⟩ := Finset.mem_image.mp hde
  obtain ⟨hd, he⟩ := Finset.mem_product.mp hdeB
  have hpN : A.card < p := by omega
  have hαpos : 0 < α := by omega
  have hαp : α < p := hαupper.trans_lt hpN
  have hsq := square_lt_of_window hG hsmall hpwinFin hαJFin
  obtain ⟨hdlt, helt⟩ :=
    reducedPair_coordinates_lt_card A hbad hp hαpos hαp hsq hd he
  exact max_le hdlt.le helt.le

private lemma primeWindow_card_le_add_one {N G : ℕ} (hGN : G ≤ N) :
    (primeWindow N G).card ≤ G + 1 := by
  calc
    (primeWindow N G).card ≤
        (Finset.Icc (2 * N - 2 * G) (2 * N - G)).card := by
      exact Finset.card_filter_le _ _
    _ = G + 1 := by
      rw [Nat.card_Icc]
      omega

private lemma grahamBound_of_basic_analytic_separation
    (A : Finset ℕ) (G : ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1)
    (hG : 0 < G) (hGN : 10 * G ≤ A.card)
    (hseparate :
      (primeWindow A.card G).card *
          (firstMomentTriples A.card A.card (A.card - 2 * G)).card +
        (firstMomentTriples A.card A.card (A.card - G)).card *
          (firstMomentTriples A.card A.card (A.card - 2 * G)).card <
        basicPrimeCollisionLower A.card G) :
    GrahamBound A := by
  by_contra hbad
  have hN : 0 < A.card := by omega
  have htwoG : 2 * G ≤ A.card := by omega
  have hD : globalD A G ≤ A.card :=
    globalD_le_card A G hbad hG (by omega)
  have hF₁ :
      (firstMomentTriples A.card (globalD A G) (A.card - G)).card ≤
        (firstMomentTriples A.card A.card (A.card - G)).card :=
    Finset.card_le_card (firstMomentTriples_mono_cap hD)
  have hF₂ :
      (firstMomentTriples A.card (globalD A G) (A.card - 2 * G)).card ≤
        (firstMomentTriples A.card A.card (A.card - 2 * G)).card :=
    Finset.card_le_card (firstMomentTriples_mono_cap hD)
  have hlower := basicPrimeCollisionLower_le_totalCollisionExcess
    A G h₀ hgcd hbad hG hGN
  have hcollision := totalCollisionExcess_le_upper A G hbad hG hGN
  have hlinear := totalLinearUpper_le_primeWindow_mul_firstMoment
    (N := A.card) (G := G) (D := globalD A G) hN htwoG
  have hbilinear := totalBilinearUpper_le_firstMoment_product
    (N := A.card) (G := G) (D := globalD A G) hN htwoG
  have hlinear' :
      totalLinearUpper A.card G (globalD A G) ≤
        (primeWindow A.card G).card *
          (firstMomentTriples A.card A.card (A.card - 2 * G)).card :=
    hlinear.trans (Nat.mul_le_mul_left _ hF₂)
  have hbilinear' :
      totalBilinearUpper A.card G (globalD A G) ≤
        (firstMomentTriples A.card A.card (A.card - G)).card *
          (firstMomentTriples A.card A.card (A.card - 2 * G)).card :=
    hbilinear.trans (Nat.mul_le_mul hF₁ hF₂)
  omega

private lemma grahamBound_of_basic_real_card_separation
    (A : Finset ℕ) (G : ℕ) (RP RQ : ℝ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1)
    (hG : 0 < G) (hGN : 10 * G ≤ A.card)
    (hRQ : 0 ≤ RQ)
    (hP : RP ≤ ((primeWindow A.card G).card : ℝ))
    (hQ : ∀ p ∈ primeWindow A.card G,
      RQ ≤ (((Finset.Icc (p - A.card) A.card).filter Nat.Prime).card : ℝ))
    (hseparate :
      ((G + 1 : ℕ) : ℝ) * firstMomentRealBound A.card (2 * G) +
          firstMomentRealBound A.card G *
            firstMomentRealBound A.card (2 * G) < RP * RQ) :
    GrahamBound A := by
  have hN : 0 < A.card := by omega
  have hGle : G ≤ A.card := by omega
  have htwoG : 2 * G ≤ A.card := by omega
  let F₁ := (firstMomentTriples A.card A.card (A.card - G)).card
  let F₂ := (firstMomentTriples A.card A.card (A.card - 2 * G)).card
  have hF₁ : (F₁ : ℝ) ≤ firstMomentRealBound A.card G := by
    dsimp only [F₁]
    exact firstMomentTriples_card_real_le_bound hN hGle
  have hF₂ : (F₂ : ℝ) ≤ firstMomentRealBound A.card (2 * G) := by
    dsimp only [F₂]
    exact firstMomentTriples_card_real_le_bound hN htwoG
  have hwindow : (primeWindow A.card G).card ≤ G + 1 :=
    primeWindow_card_le_add_one hGle
  have hwindowReal : ((primeWindow A.card G).card : ℝ) ≤
      ((G + 1 : ℕ) : ℝ) := by
    exact_mod_cast hwindow
  have hB₁nonneg : 0 ≤ firstMomentRealBound A.card G :=
    (Nat.cast_nonneg F₁).trans hF₁
  have hupperReal :
      (((primeWindow A.card G).card * F₂ + F₁ * F₂ : ℕ) : ℝ) ≤
        ((G + 1 : ℕ) : ℝ) * firstMomentRealBound A.card (2 * G) +
          firstMomentRealBound A.card G *
            firstMomentRealBound A.card (2 * G) := by
    simp only [Nat.cast_add, Nat.cast_mul]
    apply add_le_add
    · have hmul :
          ((primeWindow A.card G).card : ℝ) * (F₂ : ℝ) ≤
            ((G + 1 : ℕ) : ℝ) * firstMomentRealBound A.card (2 * G) :=
        mul_le_mul hwindowReal hF₂ (Nat.cast_nonneg F₂) (by positivity)
      simpa only [Nat.cast_add] using hmul
    · exact mul_le_mul hF₁ hF₂ (Nat.cast_nonneg F₂) hB₁nonneg
  have hlowerReal : RP * RQ ≤
      (basicPrimeCollisionLower A.card G : ℝ) :=
    real_mul_le_basicPrimeCollisionLower hRQ hP hQ
  have hstrictReal :
      (((primeWindow A.card G).card * F₂ + F₁ * F₂ : ℕ) : ℝ) <
        (basicPrimeCollisionLower A.card G : ℝ) :=
    hupperReal.trans_lt (hseparate.trans_le hlowerReal)
  have hstrictNat :
      (primeWindow A.card G).card * F₂ + F₁ * F₂ <
        basicPrimeCollisionLower A.card G := by
    exact_mod_cast hstrictReal
  apply grahamBound_of_basic_analytic_separation A G h₀ hgcd hG hGN
  simpa only [F₁, F₂] using hstrictNat
-- Explicit constants for the first-moment separation at every cardinality above 300000000.

theorem e402r_logfacts (N : ℕ) (hN : 300000000 < N) :
    (39 / 2 : ℝ) ≤ Real.log N ∧
    34000 ≤ 60 * Real.log N ^ 2 * (Real.log N - 18) ∧
    1000 * (60 * Real.log N ^ 2 * (Real.log N - 18)) ≤ (N : ℝ) := by
  have hNr : (300000000 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hNpos : (0 : ℝ) < N := by linarith
  have hl2 := Real.log_two_gt_d9
  have h1 : (39 / 2 : ℝ) + 1 / 100 ≤ Real.log 300000000 := by
    have e : (300000000 : ℝ) = 2 ^ 28 * (300000000 / 2 ^ 28) := by norm_num
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 300000000 / 2 ^ 28 by positivity)
    norm_num at h ⊢
    linarith
  have hL : (39 / 2 : ℝ) ≤ Real.log N := by
    have := Real.log_le_log (by norm_num) hNr
    linarith
  have hsq : (1521 / 4 : ℝ) ≤ Real.log N ^ 2 := by nlinarith
  refine ⟨hL, ?_, ?_⟩
  · nlinarith [mul_le_mul hsq (by linarith : (3 / 2 : ℝ) ≤ Real.log N - 18) (by norm_num) (by positivity)]
  · obtain ⟨t, ht⟩ : ∃ t, t = Real.log N - Real.log 300000000 := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]; exact sub_nonneg.mpr (Real.log_le_log (by norm_num) hNr)
    have hexp : (N : ℝ) = 300000000 * Real.exp t := by
      rw [ht, Real.exp_sub, Real.exp_log hNpos, Real.exp_log (by norm_num)]
      field_simp
    have hcub : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
      have h := Real.sum_le_exp_of_nonneg ht0 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hup : Real.log 300000000 ≤ 20 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      have : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (300000000 : ℝ) ≤ (2.7 : ℝ) ^ 20 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 20
    have hLt : Real.log N ≤ 20 + t := by linarith
    have hM0 : 0 ≤ Real.log N - 18 := by linarith
    have hL0 : 0 ≤ Real.log N := by linarith
    have hbound : Real.log N ^ 2 * (Real.log N - 18) ≤ (20 + t) ^ 2 * (2 + t) := by
      apply mul_le_mul (pow_le_pow_left₀ hL0 hLt 2) (by linarith) hM0 (by positivity)
    have hpoly : 60000 * ((20 + t) ^ 2 * (2 + t)) ≤
        300000000 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6) := by
      nlinarith [pow_nonneg ht0 2, pow_nonneg ht0 3]
    calc 1000 * (60 * Real.log N ^ 2 * (Real.log N - 18))
        = 60000 * (Real.log N ^ 2 * (Real.log N - 18)) := by ring
      _ ≤ 60000 * ((20 + t) ^ 2 * (2 + t)) := by linarith
      _ ≤ 300000000 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6) := hpoly
      _ ≤ 300000000 * Real.exp t := by linarith
      _ = N := hexp.symm

private theorem e402r_moment (N H : ℕ) (hN : 300000000 < N) (hH : H * 16384 ≤ N) :
    firstMomentRealBound N H ≤ 8 * ((H : ℝ) ^ 2 / N) * (Real.log N - 18) := by
  obtain ⟨hL, -, -⟩ := e402r_logfacts N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold firstMomentRealBound
  have hy : 0 ≤ (H : ℝ) ^ 2 / N := by positivity
  have hq : ((H ^ 2 / N : ℕ) : ℝ) ≤ (H : ℝ) ^ 2 / N := by
    have hc := (Nat.cast_div_le :
      ((H ^ 2 / N : ℕ) : ℝ) ≤ ((H ^ 2 : ℕ) : ℝ) / (N : ℝ))
    simpa only [Nat.cast_pow] using hc
  rcases Nat.eq_zero_or_pos (H ^ 2 / N) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Real.log N - 18) hy
    have e : 8 * (H : ℝ) ^ 2 / N = 8 * ((H : ℝ) ^ 2 / N) := by ring
    rw [e]
    linarith
  · have hqN : (H ^ 2 / N) * 2 ^ 28 ≤ N := by
      have h1 : (H ^ 2 / N) * N ≤ H ^ 2 := Nat.div_mul_le_self _ _
      have h2 : H ^ 2 * 2 ^ 28 ≤ N * N := by
        have := Nat.mul_le_mul hH hH
        nlinarith
      have h3 : ((H ^ 2 / N) * 2 ^ 28) * N ≤ N * N := by
        calc _ = ((H ^ 2 / N) * N) * 2 ^ 28 := by ring
          _ ≤ H ^ 2 * 2 ^ 28 := Nat.mul_le_mul_right _ h1
          _ ≤ _ := h2
      exact Nat.le_of_mul_le_mul_right h3 (by omega)
    have hq0 : (0 : ℝ) < ((H ^ 2 / N : ℕ) : ℝ) := by exact_mod_cast h0
    have hlog : Real.log ((H ^ 2 / N : ℕ) : ℝ) + 28 * Real.log 2 ≤ Real.log N := by
      have h1 : ((H ^ 2 / N : ℕ) : ℝ) * 2 ^ 28 ≤ N := by exact_mod_cast hqN
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hq0.ne' (by positivity), Real.log_pow] at h2
      simpa using h2
    have hl2 := Real.log_two_gt_d9
    have hlog' : Real.log ((H ^ 2 / N : ℕ) : ℝ) ≤ Real.log N - 77 / 4 := by linarith
    have e : 8 * (H : ℝ) ^ 2 / N = 8 * ((H : ℝ) ^ 2 / N) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hlog' hy
    linarith

private theorem e402r_separation (N G : ℕ) (hN : 300000000 < N) (hG2 : (2 * G) * 16384 ≤ N)
    (hlo : (N : ℝ) ≤ 60 * Real.log N ^ 2 * (Real.log N - 18) * G)
    (hhi : ((G : ℝ) - 1) * (60 * Real.log N ^ 2 * (Real.log N - 18)) ≤ N) :
    ((G + 1 : ℕ) : ℝ) * firstMomentRealBound N (2 * G) +
        firstMomentRealBound N G * firstMomentRealBound N (2 * G) <
      (3 * (G : ℝ) / (4 * (Real.log N + 7 / 10))) * (3 * (G : ℝ) / (4 * Real.log N)) := by
  obtain ⟨hL, hD, hDN⟩ := e402r_logfacts N hN
  have hF1 := e402r_moment N G hN
    ((Nat.mul_le_mul_right 16384 (Nat.le_mul_of_pos_left G two_pos)).trans hG2)
  have hF2 := e402r_moment N (2 * G) hN hG2
  have n1 := firstMomentRealBound_nonneg N G
  have n2 := firstMomentRealBound_nonneg N (2 * G)
  generalize firstMomentRealBound N G = F1 at *
  generalize firstMomentRealBound N (2 * G) = F2 at *
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  push_cast at hF2 ⊢
  generalize Real.log (N : ℝ) = L at *
  generalize (N : ℝ) = n at *
  have hL0 : 0 < L := by linarith
  have hM : 0 < L - 18 := by linarith
  obtain ⟨M, hMdef⟩ : ∃ M, M = L - 18 := ⟨_, rfl⟩
  rw [← hMdef] at hD hDN hlo hhi hF1 hF2 hM
  obtain ⟨D, hDdef⟩ : ∃ D, D = 60 * L ^ 2 * M := ⟨_, rfl⟩
  rw [← hDdef] at hD hDN hlo hhi
  have hD0 : 0 < D := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G : ℝ) := ⟨_, rfl⟩
  rw [← hg] at hlo hhi hF1 hF2 ⊢
  have hg1000 : 1000 ≤ g := by
    by_contra h
    have : D * g < D * 1000 := mul_lt_mul_of_pos_left (not_le.mp h) hD0
    linarith
  have hg0 : 0 < g := by linarith
  -- r = g / n
  obtain ⟨r, hr⟩ : ∃ r, r = g / n := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrD : r * D ≤ 1001 / 1000 + 1 / 100000 := by
    have h1 : g * D ≤ n + D := by linarith
    have h2 : g * D ≤ n * (1001 / 1000) := by linarith
    have : r * D = g * D / n := by rw [hr]; ring
    rw [this, div_le_iff₀ hNpos]
    linarith
  have hF1' : F1 ≤ 8 * g * (r * M) := by
    calc F1 ≤ _ := hF1
      _ = _ := by rw [hr]; ring
  have hF2' : F2 ≤ 32 * g * (r * M) := by
    calc F2 ≤ _ := hF2
      _ = _ := by rw [hr]; ring
  obtain ⟨s, hs⟩ : ∃ s, s = r * M := ⟨_, rfl⟩
  rw [← hs] at hF1' hF2'
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsL : s * (60 * L ^ 2) ≤ 1001 / 1000 + 1 / 100000 := by
    calc s * (60 * L ^ 2) = r * D := by rw [hs, hDdef]; ring
      _ ≤ _ := hrD
  have hLsq : (1521 / 4 : ℝ) ≤ L ^ 2 := by nlinarith
  have hs1 : s ≤ 1 / 20000 := by
    by_contra h
    have h := not_le.mp h
    have : 1 / 20000 * (60 * (1521 / 4)) ≤ s * (60 * L ^ 2) := by gcongr
    linarith
  have hup : (g + 1) * F2 + F1 * F2 ≤ g ^ 2 * (32 * s * (1002 / 1000)) := by
    have h1 : (g + 1) + F1 ≤ g * (1002 / 1000) := by
      have : 8 * g * s ≤ 8 * g * (1 / 20000) := by gcongr
      linarith
    calc (g + 1) * F2 + F1 * F2 = ((g + 1) + F1) * F2 := by ring
      _ ≤ (g * (1002 / 1000)) * (32 * g * s) := by gcongr
      _ = _ := by ring
  refine hup.trans_lt ?_
  have e : 3 * g / (4 * (L + 7 / 10)) * (3 * g / (4 * L)) =
      g ^ 2 * (9 / (16 * ((L + 7 / 10) * L))) := by
    field_simp
    ring
  rw [e]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [lt_div_iff₀ (by positivity)]
  have h7 : (L + 7 / 10) * L ≤ L ^ 2 * (1036 / 1000) := by nlinarith
  calc 32 * s * (1002 / 1000) * (16 * ((L + 7 / 10) * L))
      ≤ 32 * s * (1002 / 1000) * (16 * (L ^ 2 * (1036 / 1000))) := by gcongr
    _ = (s * (60 * L ^ 2)) * (32 * (1002 / 1000) * 16 * (1036 / 1000) / 60) := by ring
    _ ≤ (1001 / 1000 + 1 / 100000) * (32 * (1002 / 1000) * 16 * (1036 / 1000) / 60) := by gcongr
    _ < 9 := by norm_num

/-- Finite range. Below each composite `2 N` there is a prime at distance less than
the square root of its excess over `N`. -/
def H1 : Prop :=
  ∀ N : ℕ, 7001 ≤ N → N ≤ 300000000 → ¬ N.Prime →
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p < 2 * N ∧ (2 * N - p) ^ 2 < p - N

/-- Explicit prime density. For `N > 300000000`, each interval `[u, v]` with
`N ≤ v ≤ 2 N` and length at least `N / (60 (log N)^2 (log N - 18))` contains at least
three quarters of the expected number of primes. -/
def H2 : Prop :=
  ∀ N u v : ℕ, 300000000 < N → N ≤ v → v ≤ 2 * N → u ≤ v →
    (N : ℝ) ≤ 60 * Real.log N ^ 2 * (Real.log N - 18) * ((v : ℝ) - u) →
    3 * ((v : ℝ) - u) ≤
      4 * Real.log v * (((Finset.Icc u v).filter Nat.Prime).card : ℝ)

theorem e402r_tail (h2 : H2) (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id = 1)
    (hN : 300000000 < A.card) : GrahamBound A := by
  obtain ⟨hL, hD, hDN⟩ := e402r_logfacts A.card hN
  have hNpos : (0 : ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  obtain ⟨D, hDdef⟩ : ∃ D, D = 60 * Real.log A.card ^ 2 * (Real.log A.card - 18) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hDdef]; linarith
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = ⌈(A.card : ℝ) / D⌉₊ := ⟨_, rfl⟩
  have hlo : (A.card : ℝ) ≤ D * G := by
    have h := Nat.le_ceil ((A.card : ℝ) / D)
    rw [← hG, div_le_iff₀ hD0] at h
    linarith
  have hhi : ((G : ℝ) - 1) * D ≤ A.card := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (A.card : ℝ) / D by positivity)
    rw [← hG] at h
    have h' : (G : ℝ) - 1 ≤ (A.card : ℝ) / D := by linarith
    exact (le_div_iff₀ hD0).mp h'
  have hGpos : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hlo; linarith
    · exact h
  have hG2 : (2 * G) * 16384 ≤ A.card := by
    have hr : ((2 * G) * 16384 : ℝ) ≤ A.card := by
      have h1 : (G : ℝ) * D ≤ A.card * (1001 / 1000) := by
        rw [← hDdef] at hDN
        linarith
      have h2 : (G : ℝ) * 34000 ≤ G * D :=
        mul_le_mul_of_nonneg_left (hDdef ▸ hD) (Nat.cast_nonneg G)
      linarith
    exact_mod_cast hr
  have hsep := e402r_separation A.card G hN hG2 (hDdef ▸ hlo) (hDdef ▸ hhi)
  have hlog2 := Real.log_two_lt_d9
  refine grahamBound_of_basic_real_card_separation A G _ _ h0 hg hGpos (by omega)
    (by positivity) ?_ ?_ hsep
  · have h := h2 A.card (2 * A.card - 2 * G) (2 * A.card - G) hN (by omega) (by omega)
      (by omega) (by
        rw [← hDdef, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring_nf
        ring_nf at hlo
        exact hlo)
    have e : (((2 * A.card - G : ℕ) : ℝ) - ((2 * A.card - 2 * G : ℕ) : ℝ)) = G := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e] at h
    have hlogv : Real.log ((2 * A.card - G : ℕ) : ℝ) ≤ Real.log A.card + 7 / 10 := by
      have h1 : ((2 * A.card - G : ℕ) : ℝ) ≤ 2 * A.card := by
        exact_mod_cast Nat.sub_le (2 * A.card) G
      have h3 : (0 : ℝ) < ((2 * A.card - G : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * A.card - G)
      have h4 := Real.log_le_log h3 h1
      rw [Real.log_mul (by norm_num) hNpos.ne'] at h4
      linarith
    rw [div_le_iff₀ (by linarith)]
    unfold primeWindow
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hlogv (Nat.cast_nonneg (α := ℝ)
      ((Finset.Icc (2 * A.card - 2 * G) (2 * A.card - G)).filter Nat.Prime).card)
    linarith
  · intro p hp
    unfold primeWindow at hp
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hle : (G : ℝ) ≤ (A.card : ℝ) - ((p - A.card : ℕ) : ℝ) := by
      rw [← Nat.cast_sub (by omega)]
      exact_mod_cast (by omega : G ≤ A.card - (p - A.card))
    have h := h2 A.card (p - A.card) A.card hN le_rfl (by omega) (by omega) (by
        rw [← hDdef]
        exact hlo.trans (mul_le_mul_of_nonneg_left hle hD0.le))
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2.H2 := by
  intro h1 h2 A h0 hg hcard hcomp _ _ _
  by_cases hfin : A.card ≤ 300000000
  · obtain ⟨p, hp, hNp, hp2, hgap⟩ := h1 A.card hcard hfin hcomp
    by_contra hcon
    refine e402c_main A p h0 hg hp hNp hp2 ?_ ?_
    · intro α ha
      obtain ⟨alo, ahi⟩ := Finset.mem_Icc.mp ha
      have a1 : p - A.card ≤ α := by omega
      have a2 : p - A.card ≤ p - α := Nat.sub_le_sub_left ahi p
      have b1 : A.card - α ≤ 2 * A.card - p := by omega
      have b2 : A.card - (p - α) ≤ 2 * A.card - p := by omega
      exact ⟨(Nat.pow_le_pow_left b1 2).trans_lt (hgap.trans_le a1), by omega,
        (Nat.pow_le_pow_left b2 2).trans_lt (hgap.trans_le a2)⟩
    · intro a ha b hb
      by_contra h
      exact hcon ⟨a, ha, b, hb, Nat.le_of_not_lt h⟩
  · exact e402r_tail h2 A h0 hg (by omega)

end OMA.R_Erdos402_erdos_402_R2_H2_R2
