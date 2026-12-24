import OMAReductions.R_CarmichaelTotient_carchimaelTotient_bound_R1_H1_R1

namespace CTB

def pm : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
    if acc + e = acc then acc
    else pm f (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

theorem pm_spec (f : ℕ) : ∀ b e m acc : ℕ, e < 2 ^ f →
    pm f b e m acc % m = acc * b ^ e % m := by
  induction f with
  | zero =>
    intro b e m acc he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [pm]
  | succ f ih =>
    intro b e m acc he
    rw [pm]
    have he' : e < 2 ^ f * 2 := by rwa [pow_succ] at he
    split_ifs with h0 h1
    · have h0' : e = 0 := by omega
      subst h0'
      simp
    · have he2 : e / 2 < 2 ^ f := by omega
      rw [ih _ _ _ _ he2]
      obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
      have hk2 : e / 2 = k := by omega
      rw [hk2]
      subst hk
      have h2 : (b * b % m) ^ k ≡ (b * b) ^ k [MOD m] := (Nat.mod_modEq _ _).pow _
      have h3 : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
      have h4 := h3.mul h2
      have h5 : acc * b * (b * b) ^ k = acc * b ^ (2 * k + 1) := by
        rw [pow_succ, pow_mul, pow_two]; ring
      rw [h5] at h4
      exact h4
    · have he2 : e / 2 < 2 ^ f := by omega
      rw [ih _ _ _ _ he2]
      obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      have hk2 : e / 2 = k := by omega
      rw [hk2]
      subst hk
      have h2 : (b * b % m) ^ k ≡ (b * b) ^ k [MOD m] := (Nat.mod_modEq _ _).pow _
      have h4 := (Nat.ModEq.refl acc (n := m)).mul h2
      have h5 : acc * (b * b) ^ k = acc * b ^ (2 * k) := by
        rw [pow_mul, pow_two]
      rw [h5] at h4
      exact h4

theorem lucasN (p a : ℕ) (hp : 1 < p) (h1 : a ^ (p - 1) % p = 1)
    (hq : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) % p ≠ 1) : p.Prime := by
  have key : ∀ n : ℕ, ((a : ZMod p)) ^ n = 1 ↔ a ^ n % p = 1 := by
    intro n
    have h : ((a ^ n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) ↔ a ^ n % p = 1 := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
    simpa using h
  exact lucas_primality p (a : ZMod p) ((key _).2 h1)
    (fun q hqp hqd h => hq q hqp hqd ((key _).1 h))

def lucasB (p a : ℕ) (qs : List ℕ) : Bool :=
  (pm p a (p - 1) p 1 % p == 1) &&
    qs.all (fun q => pm p a ((p - 1) / q) p 1 % p != 1)

theorem lucasB_sound (p a : ℕ) (qs : List ℕ) (hp : 1 < p) (h : lucasB p a qs = true)
    (hqs : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs) : p.Prime := by
  simp only [lucasB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  have hlt : ∀ e, e ≤ p - 1 → e < 2 ^ p := fun e he =>
    lt_of_le_of_lt (le_trans he (Nat.sub_le _ _)) Nat.lt_two_pow_self
  apply lucasN p a hp
  · rw [pm_spec p _ _ _ _ (hlt _ le_rfl)] at h1
    simpa using h1
  · intro q hqp hqd
    have h3 := h2 q (hqs q hqp hqd)
    rw [pm_spec p _ _ _ _ (hlt _ (Nat.div_le_self _ _))] at h3
    simpa using h3

def distinctB : List ℕ → Bool
  | [] => true
  | q :: qs => !(qs.contains q) && distinctB qs

theorem distinctB_nodup : ∀ l : List ℕ, distinctB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | q :: qs, h => by
    simp only [distinctB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.2 ⟨h.1, distinctB_nodup qs h.2⟩

def chk (L : List ℕ) (c a : ℕ) (qs : List ℕ) : Bool :=
  (c == 6 || c == 12) && distinctB qs && qs.all (fun q => L.contains q) &&
    lucasB (c * qs.prod + 1) a (2 :: 3 :: qs)

abbrev Cl (c : ℕ) (S : Set ℕ) : Prop :=
  ∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (c * ∏ q ∈ T, q + 1).Prime → c * ∏ q ∈ T, q + 1 ∈ S

def Good (S : Set ℕ) (L : List ℕ) : Prop := ∀ q ∈ L, q ∈ S ∧ q.Prime

theorem good_nil (S : Set ℕ) : Good S [] := fun _ h => absurd h List.not_mem_nil

theorem stp (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S)
    (L : List ℕ) (hL : Good S L) (c a : ℕ) (qs : List ℕ) (h : chk L c a qs = true) :
    Good S ((c * qs.prod + 1) :: L) := by
  simp only [chk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hd⟩, hqsL⟩, hl⟩ := h
  have hnd := distinctB_nodup qs hd
  have hprod : ∏ q ∈ qs.toFinset, q = qs.prod := by
    rw [List.prod_toFinset _ hnd]; simp
  have hpos : 0 < qs.prod := List.prod_pos (fun q hq => (hL q (hqsL q hq)).2.pos)
  have hc6 : 6 ≤ c := by rcases hc with rfl | rfl <;> norm_num
  have hprime : (c * qs.prod + 1).Prime := by
    apply lucasB_sound _ a (2 :: 3 :: qs) _ hl
    · intro r hr hrd
      rw [Nat.add_sub_cancel] at hrd
      rcases (Nat.Prime.dvd_mul hr).1 hrd with h | h
      · have h12' : r ∣ 2 ^ 2 * 3 := by
          rcases hc with rfl | rfl
          · exact h.trans (by norm_num)
          · exact h
        rcases (Nat.Prime.dvd_mul hr).1 h12' with h' | h'
        · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h')
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h'
          simp [this]
      · obtain ⟨q, hq, hrq⟩ := (Prime.dvd_prod_iff hr.prime).1 h
        have := (Nat.prime_dvd_prime_iff_eq hr (hL q (hqsL q hq)).2).1 hrq
        subst this
        simp [hq]
    · nlinarith
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · refine ⟨?_, hprime⟩
    rcases hc with rfl | rfl
    · have := h6 qs.toFinset (fun q hq => (hL q (hqsL q (List.mem_toFinset.1 hq))).1)
        (by rw [hprod]; exact hprime)
      rwa [hprod] at this
    · have := h12 qs.toFinset (fun q hq => (hL q (hqsL q (List.mem_toFinset.1 hq))).1)
        (by rw [hprod]; exact hprime)
      rwa [hprod] at this
  · exact hL q hq

theorem finish (S : Set ℕ) (N : ℕ) (L : List ℕ) (hL : Good S L)
    (h : (distinctB L && Nat.ble N L.prod) = true) :
    ∃ F : Finset ℕ, (∀ p ∈ F, p ∈ S) ∧ N ≤ ∏ p ∈ F, p := by
  rw [Bool.and_eq_true] at h
  refine ⟨L.toFinset, fun p hp => (hL p (List.mem_toFinset.1 hp)).1, ?_⟩
  rw [List.prod_toFinset _ (distinctB_nodup L h.1)]
  simpa using Nat.le_of_ble_eq_true h.2

def L0 : List ℕ := []
theorem G0 (S : Set ℕ) (_h6 : Cl 6 S) (_h12 : Cl 12 S) : Good S L0 := good_nil S
def p0 : ℕ := 6 * ([] : List ℕ).prod + 1
def L1 : List ℕ := p0 :: L0
theorem ok0 : chk L0 6 3 ([] : List ℕ) = true := by decide +kernel
theorem G1 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L1 :=
  stp S h6 h12 L0 (G0 S h6 h12) 6 3 ([] : List ℕ) ok0
def p1 : ℕ := 12 * ([] : List ℕ).prod + 1
def L2 : List ℕ := p1 :: L1
theorem ok1 : chk L1 12 2 ([] : List ℕ) = true := by decide +kernel
theorem G2 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L2 :=
  stp S h6 h12 L1 (G1 S h6 h12) 12 2 ([] : List ℕ) ok1
def p2 : ℕ := 6 * [p0].prod + 1
def L3 : List ℕ := p2 :: L2
theorem ok2 : chk L2 6 3 [p0] = true := by decide +kernel
theorem G3 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L3 :=
  stp S h6 h12 L2 (G2 S h6 h12) 6 3 [p0] ok2
def p3 : ℕ := 6 * [p1].prod + 1
def L4 : List ℕ := p3 :: L3
theorem ok3 : chk L3 6 3 [p1] = true := by decide +kernel
theorem G4 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L4 :=
  stp S h6 h12 L3 (G3 S h6 h12) 6 3 [p1] ok3
def p4 : ℕ := 12 * [p1].prod + 1
def L5 : List ℕ := p4 :: L4
theorem ok4 : chk L4 12 5 [p1] = true := by decide +kernel
theorem G5 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L5 :=
  stp S h6 h12 L4 (G4 S h6 h12) 12 5 [p1] ok4
def p5 : ℕ := 6 * [p0, p1].prod + 1
def L6 : List ℕ := p5 :: L5
theorem ok5 : chk L5 6 2 [p0, p1] = true := by decide +kernel
theorem G6 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L6 :=
  stp S h6 h12 L5 (G5 S h6 h12) 6 2 [p0, p1] ok5
def p6 : ℕ := 12 * [p0, p1].prod + 1
def L7 : List ℕ := p6 :: L6
theorem ok6 : chk L6 12 5 [p0, p1] = true := by decide +kernel
theorem G7 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L7 :=
  stp S h6 h12 L6 (G6 S h6 h12) 12 5 [p0, p1] ok6
def p7 : ℕ := 12 * [p0, p2].prod + 1
def L8 : List ℕ := p7 :: L7
theorem ok7 : chk L7 12 2 [p0, p2] = true := by decide +kernel
theorem G8 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L8 :=
  stp S h6 h12 L7 (G7 S h6 h12) 12 2 [p0, p2] ok7
def p8 : ℕ := 6 * [p0, p3].prod + 1
def L9 : List ℕ := p8 :: L8
theorem ok8 : chk L8 6 6 [p0, p3] = true := by decide +kernel
theorem G9 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L9 :=
  stp S h6 h12 L8 (G8 S h6 h12) 6 6 [p0, p3] ok8
def p9 : ℕ := 12 * [p0, p3].prod + 1
def L10 : List ℕ := p9 :: L9
theorem ok9 : chk L9 12 2 [p0, p3] = true := by decide +kernel
theorem G10 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L10 :=
  stp S h6 h12 L9 (G9 S h6 h12) 12 2 [p0, p3] ok9
def p10 : ℕ := 12 * [p0, p5].prod + 1
def L11 : List ℕ := p10 :: L10
theorem ok10 : chk L10 12 2 [p0, p5] = true := by decide +kernel
theorem G11 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L11 :=
  stp S h6 h12 L10 (G10 S h6 h12) 12 2 [p0, p5] ok10
def p11 : ℕ := 12 * [p0, p6].prod + 1
def L12 : List ℕ := p11 :: L11
theorem ok11 : chk L11 12 2 [p0, p6] = true := by decide +kernel
theorem G12 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L12 :=
  stp S h6 h12 L11 (G11 S h6 h12) 12 2 [p0, p6] ok11
def p12 : ℕ := 12 * [p1, p2].prod + 1
def L13 : List ℕ := p12 :: L12
theorem ok12 : chk L12 12 2 [p1, p2] = true := by decide +kernel
theorem G13 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L13 :=
  stp S h6 h12 L12 (G12 S h6 h12) 12 2 [p1, p2] ok12
def p13 : ℕ := 6 * [p1, p3].prod + 1
def L14 : List ℕ := p13 :: L13
theorem ok13 : chk L13 6 3 [p1, p3] = true := by decide +kernel
theorem G14 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L14 :=
  stp S h6 h12 L13 (G13 S h6 h12) 6 3 [p1, p3] ok13
def p14 : ℕ := 6 * [p1, p5].prod + 1
def L15 : List ℕ := p14 :: L14
theorem ok14 : chk L14 6 7 [p1, p5] = true := by decide +kernel
theorem G15 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L15 :=
  stp S h6 h12 L14 (G14 S h6 h12) 6 7 [p1, p5] ok14
def p15 : ℕ := 12 * [p1, p5].prod + 1
def L16 : List ℕ := p15 :: L15
theorem ok15 : chk L15 12 5 [p1, p5] = true := by decide +kernel
theorem G16 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L16 :=
  stp S h6 h12 L15 (G15 S h6 h12) 12 5 [p1, p5] ok15
def p16 : ℕ := 6 * [p2, p4].prod + 1
def L17 : List ℕ := p16 :: L16
theorem ok16 : chk L16 6 2 [p2, p4] = true := by decide +kernel
theorem G17 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L17 :=
  stp S h6 h12 L16 (G16 S h6 h12) 6 2 [p2, p4] ok16
def p17 : ℕ := 12 * [p2, p4].prod + 1
def L18 : List ℕ := p17 :: L17
theorem ok17 : chk L17 12 6 [p2, p4] = true := by decide +kernel
theorem G18 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L18 :=
  stp S h6 h12 L17 (G17 S h6 h12) 12 6 [p2, p4] ok17
def p18 : ℕ := 6 * [p3, p4].prod + 1
def L19 : List ℕ := p18 :: L18
theorem ok18 : chk L18 6 2 [p3, p4] = true := by decide +kernel
theorem G19 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L19 :=
  stp S h6 h12 L18 (G18 S h6 h12) 6 2 [p3, p4] ok18
def p19 : ℕ := 12 * [p0, p1, p2].prod + 1
def L20 : List ℕ := p19 :: L19
theorem ok19 : chk L19 12 5 [p0, p1, p2] = true := by decide +kernel
theorem G20 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L20 :=
  stp S h6 h12 L19 (G19 S h6 h12) 12 5 [p0, p1, p2] ok19
def p20 : ℕ := 12 * [p0, p1, p3].prod + 1
def L21 : List ℕ := p20 :: L20
theorem ok20 : chk L20 12 6 [p0, p1, p3] = true := by decide +kernel
theorem G21 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L21 :=
  stp S h6 h12 L20 (G20 S h6 h12) 12 6 [p0, p1, p3] ok20
def p21 : ℕ := 12 * [p8].prod + 1
def L22 : List ℕ := p21 :: L21
theorem ok21 : chk L21 12 6 [p8] = true := by decide +kernel
theorem G22 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L22 :=
  stp S h6 h12 L21 (G21 S h6 h12) 12 6 [p8] ok21
def p22 : ℕ := 6 * [p13].prod + 1
def L23 : List ℕ := p22 :: L22
theorem ok22 : chk L22 6 3 [p13] = true := by decide +kernel
theorem G23 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L23 :=
  stp S h6 h12 L22 (G22 S h6 h12) 6 3 [p13] ok22
def p23 : ℕ := 12 * [p13, p15, p16].prod + 1
def L24 : List ℕ := p23 :: L23
theorem ok23 : chk L23 12 5 [p13, p15, p16] = true := by decide +kernel
theorem G24 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L24 :=
  stp S h6 h12 L23 (G23 S h6 h12) 12 5 [p13, p15, p16] ok23
def p24 : ℕ := 12 * [p2, p12, p14].prod + 1
def L25 : List ℕ := p24 :: L24
theorem ok24 : chk L24 12 2 [p2, p12, p14] = true := by decide +kernel
theorem G25 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L25 :=
  stp S h6 h12 L24 (G24 S h6 h12) 12 2 [p2, p12, p14] ok24
def p25 : ℕ := 12 * [p2, p10, p13].prod + 1
def L26 : List ℕ := p25 :: L25
theorem ok25 : chk L25 12 6 [p2, p10, p13] = true := by decide +kernel
theorem G26 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L26 :=
  stp S h6 h12 L25 (G25 S h6 h12) 12 6 [p2, p10, p13] ok25
def p26 : ℕ := 12 * [p4, p6, p18].prod + 1
def L27 : List ℕ := p26 :: L26
theorem ok26 : chk L26 12 2 [p4, p6, p18] = true := by decide +kernel
theorem G27 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L27 :=
  stp S h6 h12 L26 (G26 S h6 h12) 12 2 [p4, p6, p18] ok26
def p27 : ℕ := 12 * [p4, p18, p25].prod + 1
def L28 : List ℕ := p27 :: L27
theorem ok27 : chk L27 12 6 [p4, p18, p25] = true := by decide +kernel
theorem G28 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L28 :=
  stp S h6 h12 L27 (G27 S h6 h12) 12 6 [p4, p18, p25] ok27
def p28 : ℕ := 12 * [p2, p6, p8].prod + 1
def L29 : List ℕ := p28 :: L28
theorem ok28 : chk L28 12 2 [p2, p6, p8] = true := by decide +kernel
theorem G29 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L29 :=
  stp S h6 h12 L28 (G28 S h6 h12) 12 2 [p2, p6, p8] ok28
def p29 : ℕ := 12 * [p25].prod + 1
def L30 : List ℕ := p29 :: L29
theorem ok29 : chk L29 12 2 [p25] = true := by decide +kernel
theorem G30 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L30 :=
  stp S h6 h12 L29 (G29 S h6 h12) 12 2 [p25] ok29
def p30 : ℕ := 12 * [p15, p18, p21].prod + 1
def L31 : List ℕ := p30 :: L30
theorem ok30 : chk L30 12 2 [p15, p18, p21] = true := by decide +kernel
theorem G31 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L31 :=
  stp S h6 h12 L30 (G30 S h6 h12) 12 2 [p15, p18, p21] ok30
def p31 : ℕ := 6 * [p18, p22].prod + 1
def L32 : List ℕ := p31 :: L31
theorem ok31 : chk L31 6 5 [p18, p22] = true := by decide +kernel
theorem G32 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L32 :=
  stp S h6 h12 L31 (G31 S h6 h12) 6 5 [p18, p22] ok31
def p32 : ℕ := 6 * [p19, p21, p31].prod + 1
def L33 : List ℕ := p32 :: L32
theorem ok32 : chk L32 6 2 [p19, p21, p31] = true := by decide +kernel
theorem G33 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L33 :=
  stp S h6 h12 L32 (G32 S h6 h12) 6 2 [p19, p21, p31] ok32
def p33 : ℕ := 6 * [p1, p23].prod + 1
def L34 : List ℕ := p33 :: L33
theorem ok33 : chk L33 6 6 [p1, p23] = true := by decide +kernel
theorem G34 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L34 :=
  stp S h6 h12 L33 (G33 S h6 h12) 6 6 [p1, p23] ok33
def p34 : ℕ := 12 * [p3, p17, p24].prod + 1
def L35 : List ℕ := p34 :: L34
theorem ok34 : chk L34 12 5 [p3, p17, p24] = true := by decide +kernel
theorem G35 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L35 :=
  stp S h6 h12 L34 (G34 S h6 h12) 12 5 [p3, p17, p24] ok34
def p35 : ℕ := 12 * [p1, p5, p17].prod + 1
def L36 : List ℕ := p35 :: L35
theorem ok35 : chk L35 12 2 [p1, p5, p17] = true := by decide +kernel
theorem G36 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L36 :=
  stp S h6 h12 L35 (G35 S h6 h12) 12 2 [p1, p5, p17] ok35
def p36 : ℕ := 12 * [p5, p9, p22].prod + 1
def L37 : List ℕ := p36 :: L36
theorem ok36 : chk L36 12 2 [p5, p9, p22] = true := by decide +kernel
theorem G37 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L37 :=
  stp S h6 h12 L36 (G36 S h6 h12) 12 2 [p5, p9, p22] ok36
def p37 : ℕ := 6 * [p28].prod + 1
def L38 : List ℕ := p37 :: L37
theorem ok37 : chk L37 6 3 [p28] = true := by decide +kernel
theorem G38 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L38 :=
  stp S h6 h12 L37 (G37 S h6 h12) 6 3 [p28] ok37
def p38 : ℕ := 6 * [p36].prod + 1
def L39 : List ℕ := p38 :: L38
theorem ok38 : chk L38 6 3 [p36] = true := by decide +kernel
theorem G39 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L39 :=
  stp S h6 h12 L38 (G38 S h6 h12) 6 3 [p36] ok38
def p39 : ℕ := 6 * [p23, p30, p36].prod + 1
def L40 : List ℕ := p39 :: L39
theorem ok39 : chk L39 6 3 [p23, p30, p36] = true := by decide +kernel
theorem G40 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L40 :=
  stp S h6 h12 L39 (G39 S h6 h12) 6 3 [p23, p30, p36] ok39
def p40 : ℕ := 6 * [p38, p39].prod + 1
def L41 : List ℕ := p40 :: L40
theorem ok40 : chk L40 6 5 [p38, p39] = true := by decide +kernel
theorem G41 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L41 :=
  stp S h6 h12 L40 (G40 S h6 h12) 6 5 [p38, p39] ok40
def p41 : ℕ := 12 * [p5, p27, p33].prod + 1
def L42 : List ℕ := p41 :: L41
theorem ok41 : chk L41 12 5 [p5, p27, p33] = true := by decide +kernel
theorem G42 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L42 :=
  stp S h6 h12 L41 (G41 S h6 h12) 12 5 [p5, p27, p33] ok41
def p42 : ℕ := 12 * [p19, p27, p28].prod + 1
def L43 : List ℕ := p42 :: L42
theorem ok42 : chk L42 12 10 [p19, p27, p28] = true := by decide +kernel
theorem G43 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L43 :=
  stp S h6 h12 L42 (G42 S h6 h12) 12 10 [p19, p27, p28] ok42
def p43 : ℕ := 12 * [p12, p33, p34].prod + 1
def L44 : List ℕ := p43 :: L43
theorem ok43 : chk L43 12 2 [p12, p33, p34] = true := by decide +kernel
theorem G44 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L44 :=
  stp S h6 h12 L43 (G43 S h6 h12) 12 2 [p12, p33, p34] ok43
def p44 : ℕ := 12 * [p1, p26, p39].prod + 1
def L45 : List ℕ := p44 :: L44
theorem ok44 : chk L44 12 2 [p1, p26, p39] = true := by decide +kernel
theorem G45 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L45 :=
  stp S h6 h12 L44 (G44 S h6 h12) 12 2 [p1, p26, p39] ok44
def p45 : ℕ := 6 * [p8, p27, p28].prod + 1
def L46 : List ℕ := p45 :: L45
theorem ok45 : chk L45 6 2 [p8, p27, p28] = true := by decide +kernel
theorem G46 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L46 :=
  stp S h6 h12 L45 (G45 S h6 h12) 6 2 [p8, p27, p28] ok45
def p46 : ℕ := 12 * [p14, p41].prod + 1
def L47 : List ℕ := p46 :: L46
theorem ok46 : chk L46 12 2 [p14, p41] = true := by decide +kernel
theorem G47 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L47 :=
  stp S h6 h12 L46 (G46 S h6 h12) 12 2 [p14, p41] ok46
def p47 : ℕ := 6 * [p6, p26, p45].prod + 1
def L48 : List ℕ := p47 :: L47
theorem ok47 : chk L47 6 7 [p6, p26, p45] = true := by decide +kernel
theorem G48 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L48 :=
  stp S h6 h12 L47 (G47 S h6 h12) 6 7 [p6, p26, p45] ok47
def p48 : ℕ := 12 * [p3, p22, p43].prod + 1
def L49 : List ℕ := p48 :: L48
theorem ok48 : chk L48 12 2 [p3, p22, p43] = true := by decide +kernel
theorem G49 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L49 :=
  stp S h6 h12 L48 (G48 S h6 h12) 12 2 [p3, p22, p43] ok48
def p49 : ℕ := 12 * [p7, p16, p47].prod + 1
def L50 : List ℕ := p49 :: L49
theorem ok49 : chk L49 12 6 [p7, p16, p47] = true := by decide +kernel
theorem G50 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L50 :=
  stp S h6 h12 L49 (G49 S h6 h12) 12 6 [p7, p16, p47] ok49
def p50 : ℕ := 6 * [p35, p38, p45].prod + 1
def L51 : List ℕ := p50 :: L50
theorem ok50 : chk L50 6 5 [p35, p38, p45] = true := by decide +kernel
theorem G51 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L51 :=
  stp S h6 h12 L50 (G50 S h6 h12) 6 5 [p35, p38, p45] ok50
def p51 : ℕ := 12 * [p20, p29, p30].prod + 1
def L52 : List ℕ := p51 :: L51
theorem ok51 : chk L51 12 2 [p20, p29, p30] = true := by decide +kernel
theorem G52 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L52 :=
  stp S h6 h12 L51 (G51 S h6 h12) 12 2 [p20, p29, p30] ok51
def p52 : ℕ := 12 * [p29, p32].prod + 1
def L53 : List ℕ := p52 :: L52
theorem ok52 : chk L52 12 2 [p29, p32] = true := by decide +kernel
theorem G53 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L53 :=
  stp S h6 h12 L52 (G52 S h6 h12) 12 2 [p29, p32] ok52
def p53 : ℕ := 6 * [p10, p13, p47].prod + 1
def L54 : List ℕ := p53 :: L53
theorem ok53 : chk L53 6 3 [p10, p13, p47] = true := by decide +kernel
theorem G54 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L54 :=
  stp S h6 h12 L53 (G53 S h6 h12) 6 3 [p10, p13, p47] ok53
def p54 : ℕ := 12 * [p10, p11, p45].prod + 1
def L55 : List ℕ := p54 :: L54
theorem ok54 : chk L54 12 2 [p10, p11, p45] = true := by decide +kernel
theorem G55 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L55 :=
  stp S h6 h12 L54 (G54 S h6 h12) 12 2 [p10, p11, p45] ok54
def p55 : ℕ := 6 * [p10, p43, p53].prod + 1
def L56 : List ℕ := p55 :: L55
theorem ok55 : chk L55 6 2 [p10, p43, p53] = true := by decide +kernel
theorem G56 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L56 :=
  stp S h6 h12 L55 (G55 S h6 h12) 6 2 [p10, p43, p53] ok55
def p56 : ℕ := 12 * [p23, p49, p50].prod + 1
def L57 : List ℕ := p56 :: L56
theorem ok56 : chk L56 12 6 [p23, p49, p50] = true := by decide +kernel
theorem G57 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L57 :=
  stp S h6 h12 L56 (G56 S h6 h12) 12 6 [p23, p49, p50] ok56
def p57 : ℕ := 12 * [p8, p55].prod + 1
def L58 : List ℕ := p57 :: L57
theorem ok57 : chk L57 12 5 [p8, p55] = true := by decide +kernel
theorem G58 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L58 :=
  stp S h6 h12 L57 (G57 S h6 h12) 12 5 [p8, p55] ok57
def p58 : ℕ := 6 * [p42, p45, p51].prod + 1
def L59 : List ℕ := p58 :: L58
theorem ok58 : chk L58 6 2 [p42, p45, p51] = true := by decide +kernel
theorem G59 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L59 :=
  stp S h6 h12 L58 (G58 S h6 h12) 6 2 [p42, p45, p51] ok58
def p59 : ℕ := 6 * [p26, p58].prod + 1
def L60 : List ℕ := p59 :: L59
theorem ok59 : chk L59 6 2 [p26, p58] = true := by decide +kernel
theorem G60 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L60 :=
  stp S h6 h12 L59 (G59 S h6 h12) 6 2 [p26, p58] ok59
def p60 : ℕ := 6 * [p27, p41, p46].prod + 1
def L61 : List ℕ := p60 :: L60
theorem ok60 : chk L60 6 3 [p27, p41, p46] = true := by decide +kernel
theorem G61 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L61 :=
  stp S h6 h12 L60 (G60 S h6 h12) 6 3 [p27, p41, p46] ok60
def p61 : ℕ := 6 * [p3, p59].prod + 1
def L62 : List ℕ := p61 :: L61
theorem ok61 : chk L61 6 3 [p3, p59] = true := by decide +kernel
theorem G62 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L62 :=
  stp S h6 h12 L61 (G61 S h6 h12) 6 3 [p3, p59] ok61
def p62 : ℕ := 12 * [p38, p55].prod + 1
def L63 : List ℕ := p62 :: L62
theorem ok62 : chk L62 12 2 [p38, p55] = true := by decide +kernel
theorem G63 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L63 :=
  stp S h6 h12 L62 (G62 S h6 h12) 12 2 [p38, p55] ok62
def p63 : ℕ := 6 * [p46, p58].prod + 1
def L64 : List ℕ := p63 :: L63
theorem ok63 : chk L63 6 2 [p46, p58] = true := by decide +kernel
theorem G64 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L64 :=
  stp S h6 h12 L63 (G63 S h6 h12) 6 2 [p46, p58] ok63
def p64 : ℕ := 6 * [p1, p34, p60].prod + 1
def L65 : List ℕ := p64 :: L64
theorem ok64 : chk L64 6 3 [p1, p34, p60] = true := by decide +kernel
theorem G65 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L65 :=
  stp S h6 h12 L64 (G64 S h6 h12) 6 3 [p1, p34, p60] ok64
def p65 : ℕ := 6 * [p2, p15, p55].prod + 1
def L66 : List ℕ := p65 :: L65
theorem ok65 : chk L65 6 5 [p2, p15, p55] = true := by decide +kernel
theorem G66 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L66 :=
  stp S h6 h12 L65 (G65 S h6 h12) 6 5 [p2, p15, p55] ok65
def p66 : ℕ := 12 * [p22, p59].prod + 1
def L67 : List ℕ := p66 :: L66
theorem ok66 : chk L66 12 2 [p22, p59] = true := by decide +kernel
theorem G67 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L67 :=
  stp S h6 h12 L66 (G66 S h6 h12) 12 2 [p22, p59] ok66
def p67 : ℕ := 12 * [p17, p24, p63].prod + 1
def L68 : List ℕ := p67 :: L67
theorem ok67 : chk L67 12 2 [p17, p24, p63] = true := by decide +kernel
theorem G68 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L68 :=
  stp S h6 h12 L67 (G67 S h6 h12) 12 2 [p17, p24, p63] ok67
def p68 : ℕ := 6 * [p0, p5, p59].prod + 1
def L69 : List ℕ := p68 :: L68
theorem ok68 : chk L68 6 2 [p0, p5, p59] = true := by decide +kernel
theorem G69 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L69 :=
  stp S h6 h12 L68 (G68 S h6 h12) 6 2 [p0, p5, p59] ok68
def p69 : ℕ := 6 * [p16, p33, p59].prod + 1
def L70 : List ℕ := p69 :: L69
theorem ok69 : chk L69 6 2 [p16, p33, p59] = true := by decide +kernel
theorem G70 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L70 :=
  stp S h6 h12 L69 (G69 S h6 h12) 6 2 [p16, p33, p59] ok69
def p70 : ℕ := 12 * [p32, p40, p52].prod + 1
def L71 : List ℕ := p70 :: L70
theorem ok70 : chk L70 12 2 [p32, p40, p52] = true := by decide +kernel
theorem G71 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L71 :=
  stp S h6 h12 L70 (G70 S h6 h12) 12 2 [p32, p40, p52] ok70
def p71 : ℕ := 6 * [p32, p62].prod + 1
def L72 : List ℕ := p71 :: L71
theorem ok71 : chk L71 6 3 [p32, p62] = true := by decide +kernel
theorem G72 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L72 :=
  stp S h6 h12 L71 (G71 S h6 h12) 6 3 [p32, p62] ok71
def p72 : ℕ := 6 * [p9, p56].prod + 1
def L73 : List ℕ := p72 :: L72
theorem ok72 : chk L72 6 3 [p9, p56] = true := by decide +kernel
theorem G73 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L73 :=
  stp S h6 h12 L72 (G72 S h6 h12) 6 3 [p9, p56] ok72
def p73 : ℕ := 6 * [p26, p37, p63].prod + 1
def L74 : List ℕ := p73 :: L73
theorem ok73 : chk L73 6 3 [p26, p37, p63] = true := by decide +kernel
theorem G74 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L74 :=
  stp S h6 h12 L73 (G73 S h6 h12) 6 3 [p26, p37, p63] ok73
def p74 : ℕ := 12 * [p14, p52, p65].prod + 1
def L75 : List ℕ := p74 :: L74
theorem ok74 : chk L74 12 2 [p14, p52, p65] = true := by decide +kernel
theorem G75 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L75 :=
  stp S h6 h12 L74 (G74 S h6 h12) 12 2 [p14, p52, p65] ok74
def p75 : ℕ := 12 * [p3, p73, p74].prod + 1
def L76 : List ℕ := p75 :: L75
theorem ok75 : chk L75 12 5 [p3, p73, p74] = true := by decide +kernel
theorem G76 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L76 :=
  stp S h6 h12 L75 (G75 S h6 h12) 12 5 [p3, p73, p74] ok75
def p76 : ℕ := 6 * [p11, p75].prod + 1
def L77 : List ℕ := p76 :: L76
theorem ok76 : chk L76 6 3 [p11, p75] = true := by decide +kernel
theorem G77 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L77 :=
  stp S h6 h12 L76 (G76 S h6 h12) 6 3 [p11, p75] ok76
def p77 : ℕ := 12 * [p25, p51, p76].prod + 1
def L78 : List ℕ := p77 :: L77
theorem ok77 : chk L77 12 2 [p25, p51, p76] = true := by decide +kernel
theorem G78 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L78 :=
  stp S h6 h12 L77 (G77 S h6 h12) 12 2 [p25, p51, p76] ok77
def p78 : ℕ := 6 * [p33, p64, p76].prod + 1
def L79 : List ℕ := p78 :: L78
theorem ok78 : chk L78 6 2 [p33, p64, p76] = true := by decide +kernel
theorem G79 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L79 :=
  stp S h6 h12 L78 (G78 S h6 h12) 6 2 [p33, p64, p76] ok78
def p79 : ℕ := 6 * [p16, p66, p75].prod + 1
def L80 : List ℕ := p79 :: L79
theorem ok79 : chk L79 6 3 [p16, p66, p75] = true := by decide +kernel
theorem G80 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L80 :=
  stp S h6 h12 L79 (G79 S h6 h12) 6 3 [p16, p66, p75] ok79
def p80 : ℕ := 12 * [p55, p59, p66].prod + 1
def L81 : List ℕ := p80 :: L80
theorem ok80 : chk L80 12 2 [p55, p59, p66] = true := by decide +kernel
theorem G81 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L81 :=
  stp S h6 h12 L80 (G80 S h6 h12) 12 2 [p55, p59, p66] ok80
def p81 : ℕ := 6 * [p48, p79].prod + 1
def L82 : List ℕ := p81 :: L81
theorem ok81 : chk L81 6 2 [p48, p79] = true := by decide +kernel
theorem G82 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L82 :=
  stp S h6 h12 L81 (G81 S h6 h12) 6 2 [p48, p79] ok81
def p82 : ℕ := 12 * [p1, p51, p77].prod + 1
def L83 : List ℕ := p82 :: L82
theorem ok82 : chk L82 12 2 [p1, p51, p77] = true := by decide +kernel
theorem G83 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L83 :=
  stp S h6 h12 L82 (G82 S h6 h12) 12 2 [p1, p51, p77] ok82
def p83 : ℕ := 6 * [p63, p65, p74].prod + 1
def L84 : List ℕ := p83 :: L83
theorem ok83 : chk L83 6 3 [p63, p65, p74] = true := by decide +kernel
theorem G84 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L84 :=
  stp S h6 h12 L83 (G83 S h6 h12) 6 3 [p63, p65, p74] ok83
def p84 : ℕ := 12 * [p53, p83].prod + 1
def L85 : List ℕ := p84 :: L84
theorem ok84 : chk L84 12 2 [p53, p83] = true := by decide +kernel
theorem G85 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L85 :=
  stp S h6 h12 L84 (G84 S h6 h12) 12 2 [p53, p83] ok84
def p85 : ℕ := 6 * [p1, p4, p77].prod + 1
def L86 : List ℕ := p85 :: L85
theorem ok85 : chk L85 6 3 [p1, p4, p77] = true := by decide +kernel
theorem G86 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L86 :=
  stp S h6 h12 L85 (G85 S h6 h12) 6 3 [p1, p4, p77] ok85
def p86 : ℕ := 12 * [p21, p25, p76].prod + 1
def L87 : List ℕ := p86 :: L86
theorem ok86 : chk L86 12 2 [p21, p25, p76] = true := by decide +kernel
theorem G87 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L87 :=
  stp S h6 h12 L86 (G86 S h6 h12) 12 2 [p21, p25, p76] ok86
def p87 : ℕ := 12 * [p29, p49, p85].prod + 1
def L88 : List ℕ := p87 :: L87
theorem ok87 : chk L87 12 6 [p29, p49, p85] = true := by decide +kernel
theorem G88 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L88 :=
  stp S h6 h12 L87 (G87 S h6 h12) 12 6 [p29, p49, p85] ok87
def p88 : ℕ := 6 * [p2, p86].prod + 1
def L89 : List ℕ := p88 :: L88
theorem ok88 : chk L88 6 2 [p2, p86] = true := by decide +kernel
theorem G89 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L89 :=
  stp S h6 h12 L88 (G88 S h6 h12) 6 2 [p2, p86] ok88
def p89 : ℕ := 6 * [p37, p66, p76].prod + 1
def L90 : List ℕ := p89 :: L89
theorem ok89 : chk L89 6 3 [p37, p66, p76] = true := by decide +kernel
theorem G90 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L90 :=
  stp S h6 h12 L89 (G89 S h6 h12) 6 3 [p37, p66, p76] ok89
def p90 : ℕ := 6 * [p10, p88].prod + 1
def L91 : List ℕ := p90 :: L90
theorem ok90 : chk L90 6 2 [p10, p88] = true := by decide +kernel
theorem G91 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L91 :=
  stp S h6 h12 L90 (G90 S h6 h12) 6 2 [p10, p88] ok90
def p91 : ℕ := 12 * [p26, p31, p82].prod + 1
def L92 : List ℕ := p91 :: L91
theorem ok91 : chk L91 12 2 [p26, p31, p82] = true := by decide +kernel
theorem G92 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L92 :=
  stp S h6 h12 L91 (G91 S h6 h12) 12 2 [p26, p31, p82] ok91
def p92 : ℕ := 6 * [p35, p49, p77].prod + 1
def L93 : List ℕ := p92 :: L92
theorem ok92 : chk L92 6 3 [p35, p49, p77] = true := by decide +kernel
theorem G93 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L93 :=
  stp S h6 h12 L92 (G92 S h6 h12) 6 3 [p35, p49, p77] ok92
def p93 : ℕ := 12 * [p17, p35, p90].prod + 1
def L94 : List ℕ := p93 :: L93
theorem ok93 : chk L93 12 2 [p17, p35, p90] = true := by decide +kernel
theorem G94 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L94 :=
  stp S h6 h12 L93 (G93 S h6 h12) 12 2 [p17, p35, p90] ok93
def p94 : ℕ := 6 * [p38, p46, p87].prod + 1
def L95 : List ℕ := p94 :: L94
theorem ok94 : chk L94 6 7 [p38, p46, p87] = true := by decide +kernel
theorem G95 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L95 :=
  stp S h6 h12 L94 (G94 S h6 h12) 6 7 [p38, p46, p87] ok94
def p95 : ℕ := 6 * [p0, p36, p77].prod + 1
def L96 : List ℕ := p95 :: L95
theorem ok95 : chk L95 6 2 [p0, p36, p77] = true := by decide +kernel
theorem G96 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L96 :=
  stp S h6 h12 L95 (G95 S h6 h12) 6 2 [p0, p36, p77] ok95
def p96 : ℕ := 12 * [p1, p76].prod + 1
def L97 : List ℕ := p96 :: L96
theorem ok96 : chk L96 12 2 [p1, p76] = true := by decide +kernel
theorem G97 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L97 :=
  stp S h6 h12 L96 (G96 S h6 h12) 12 2 [p1, p76] ok96
def p97 : ℕ := 6 * [p3, p14, p75].prod + 1
def L98 : List ℕ := p97 :: L97
theorem ok97 : chk L97 6 3 [p3, p14, p75] = true := by decide +kernel
theorem G98 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L98 :=
  stp S h6 h12 L97 (G97 S h6 h12) 6 3 [p3, p14, p75] ok97
def p98 : ℕ := 12 * [p35, p56, p76].prod + 1
def L99 : List ℕ := p98 :: L98
theorem ok98 : chk L98 12 2 [p35, p56, p76] = true := by decide +kernel
theorem G99 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L99 :=
  stp S h6 h12 L98 (G98 S h6 h12) 12 2 [p35, p56, p76] ok98
def p99 : ℕ := 12 * [p43, p61, p90].prod + 1
def L100 : List ℕ := p99 :: L99
theorem ok99 : chk L99 12 2 [p43, p61, p90] = true := by decide +kernel
theorem G100 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L100 :=
  stp S h6 h12 L99 (G99 S h6 h12) 12 2 [p43, p61, p90] ok99
def p100 : ℕ := 6 * [p40, p97].prod + 1
def L101 : List ℕ := p100 :: L100
theorem ok100 : chk L100 6 3 [p40, p97] = true := by decide +kernel
theorem G101 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L101 :=
  stp S h6 h12 L100 (G100 S h6 h12) 6 3 [p40, p97] ok100
def p101 : ℕ := 6 * [p28, p39, p80].prod + 1
def L102 : List ℕ := p101 :: L101
theorem ok101 : chk L101 6 5 [p28, p39, p80] = true := by decide +kernel
theorem G102 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L102 :=
  stp S h6 h12 L101 (G101 S h6 h12) 6 5 [p28, p39, p80] ok101
def p102 : ℕ := 12 * [p0, p39, p85].prod + 1
def L103 : List ℕ := p102 :: L102
theorem ok102 : chk L102 12 2 [p0, p39, p85] = true := by decide +kernel
theorem G103 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L103 :=
  stp S h6 h12 L102 (G102 S h6 h12) 12 2 [p0, p39, p85] ok102
def p103 : ℕ := 6 * [p3, p45, p101].prod + 1
def L104 : List ℕ := p103 :: L103
theorem ok103 : chk L103 6 2 [p3, p45, p101] = true := by decide +kernel
theorem G104 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L104 :=
  stp S h6 h12 L103 (G103 S h6 h12) 6 2 [p3, p45, p101] ok103
def p104 : ℕ := 6 * [p21, p86].prod + 1
def L105 : List ℕ := p104 :: L104
theorem ok104 : chk L104 6 3 [p21, p86] = true := by decide +kernel
theorem G105 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L105 :=
  stp S h6 h12 L104 (G104 S h6 h12) 6 3 [p21, p86] ok104
def p105 : ℕ := 6 * [p63, p100].prod + 1
def L106 : List ℕ := p105 :: L105
theorem ok105 : chk L105 6 7 [p63, p100] = true := by decide +kernel
theorem G106 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L106 :=
  stp S h6 h12 L105 (G105 S h6 h12) 6 7 [p63, p100] ok105
def p106 : ℕ := 12 * [p71, p87].prod + 1
def L107 : List ℕ := p106 :: L106
theorem ok106 : chk L106 12 2 [p71, p87] = true := by decide +kernel
theorem G107 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L107 :=
  stp S h6 h12 L106 (G106 S h6 h12) 12 2 [p71, p87] ok106
def p107 : ℕ := 6 * [p31, p65, p98].prod + 1
def L108 : List ℕ := p107 :: L107
theorem ok107 : chk L107 6 3 [p31, p65, p98] = true := by decide +kernel
theorem G108 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L108 :=
  stp S h6 h12 L107 (G107 S h6 h12) 6 3 [p31, p65, p98] ok107
def p108 : ℕ := 12 * [p63, p96].prod + 1
def L109 : List ℕ := p108 :: L108
theorem ok108 : chk L108 12 6 [p63, p96] = true := by decide +kernel
theorem G109 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L109 :=
  stp S h6 h12 L108 (G108 S h6 h12) 12 6 [p63, p96] ok108
def p109 : ℕ := 6 * [p40, p51, p108].prod + 1
def L110 : List ℕ := p109 :: L109
theorem ok109 : chk L109 6 2 [p40, p51, p108] = true := by decide +kernel
theorem G110 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L110 :=
  stp S h6 h12 L109 (G109 S h6 h12) 6 2 [p40, p51, p108] ok109
def p110 : ℕ := 12 * [p0, p46, p84].prod + 1
def L111 : List ℕ := p110 :: L110
theorem ok110 : chk L110 12 6 [p0, p46, p84] = true := by decide +kernel
theorem G111 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L111 :=
  stp S h6 h12 L110 (G110 S h6 h12) 12 6 [p0, p46, p84] ok110
def p111 : ℕ := 12 * [p38, p57, p89].prod + 1
def L112 : List ℕ := p111 :: L111
theorem ok111 : chk L111 12 2 [p38, p57, p89] = true := by decide +kernel
theorem G112 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L112 :=
  stp S h6 h12 L111 (G111 S h6 h12) 12 2 [p38, p57, p89] ok111
def p112 : ℕ := 6 * [p22, p32, p89].prod + 1
def L113 : List ℕ := p112 :: L112
theorem ok112 : chk L112 6 2 [p22, p32, p89] = true := by decide +kernel
theorem G113 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L113 :=
  stp S h6 h12 L112 (G112 S h6 h12) 6 2 [p22, p32, p89] ok112
def p113 : ℕ := 6 * [p43, p65, p78].prod + 1
def L114 : List ℕ := p113 :: L113
theorem ok113 : chk L113 6 6 [p43, p65, p78] = true := by decide +kernel
theorem G114 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L114 :=
  stp S h6 h12 L113 (G113 S h6 h12) 6 6 [p43, p65, p78] ok113
def p114 : ℕ := 12 * [p4, p52, p84].prod + 1
def L115 : List ℕ := p114 :: L114
theorem ok114 : chk L114 12 2 [p4, p52, p84] = true := by decide +kernel
theorem G115 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L115 :=
  stp S h6 h12 L114 (G114 S h6 h12) 12 2 [p4, p52, p84] ok114
def p115 : ℕ := 6 * [p31, p57, p96].prod + 1
def L116 : List ℕ := p115 :: L115
theorem ok115 : chk L115 6 2 [p31, p57, p96] = true := by decide +kernel
theorem G116 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L116 :=
  stp S h6 h12 L115 (G115 S h6 h12) 6 2 [p31, p57, p96] ok115
def p116 : ℕ := 6 * [p33, p43, p106].prod + 1
def L117 : List ℕ := p116 :: L116
theorem ok116 : chk L116 6 2 [p33, p43, p106] = true := by decide +kernel
theorem G117 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L117 :=
  stp S h6 h12 L116 (G116 S h6 h12) 6 2 [p33, p43, p106] ok116
def p117 : ℕ := 12 * [p14, p114].prod + 1
def L118 : List ℕ := p117 :: L117
theorem ok117 : chk L117 12 5 [p14, p114] = true := by decide +kernel
theorem G118 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L118 :=
  stp S h6 h12 L117 (G117 S h6 h12) 12 5 [p14, p114] ok117
def p118 : ℕ := 12 * [p25, p60, p83].prod + 1
def L119 : List ℕ := p118 :: L118
theorem ok118 : chk L118 12 2 [p25, p60, p83] = true := by decide +kernel
theorem G119 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L119 :=
  stp S h6 h12 L118 (G118 S h6 h12) 12 2 [p25, p60, p83] ok118
def p119 : ℕ := 6 * [p6, p39, p83].prod + 1
def L120 : List ℕ := p119 :: L119
theorem ok119 : chk L119 6 3 [p6, p39, p83] = true := by decide +kernel
theorem G120 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L120 :=
  stp S h6 h12 L119 (G119 S h6 h12) 6 3 [p6, p39, p83] ok119
def p120 : ℕ := 6 * [p88, p104].prod + 1
def L121 : List ℕ := p120 :: L120
theorem ok120 : chk L120 6 5 [p88, p104] = true := by decide +kernel
theorem G121 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L121 :=
  stp S h6 h12 L120 (G120 S h6 h12) 6 5 [p88, p104] ok120
def p121 : ℕ := 6 * [p22, p62, p78].prod + 1
def L122 : List ℕ := p121 :: L121
theorem ok121 : chk L121 6 3 [p22, p62, p78] = true := by decide +kernel
theorem G122 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L122 :=
  stp S h6 h12 L121 (G121 S h6 h12) 6 3 [p22, p62, p78] ok121
def p122 : ℕ := 12 * [p14, p119].prod + 1
def L123 : List ℕ := p122 :: L122
theorem ok122 : chk L122 12 2 [p14, p119] = true := by decide +kernel
theorem G123 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L123 :=
  stp S h6 h12 L122 (G122 S h6 h12) 12 2 [p14, p119] ok122
def p123 : ℕ := 12 * [p7, p62, p115].prod + 1
def L124 : List ℕ := p123 :: L123
theorem ok123 : chk L123 12 2 [p7, p62, p115] = true := by decide +kernel
theorem G124 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L124 :=
  stp S h6 h12 L123 (G123 S h6 h12) 12 2 [p7, p62, p115] ok123
def p124 : ℕ := 6 * [p9, p66, p108].prod + 1
def L125 : List ℕ := p124 :: L124
theorem ok124 : chk L124 6 3 [p9, p66, p108] = true := by decide +kernel
theorem G125 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L125 :=
  stp S h6 h12 L124 (G124 S h6 h12) 6 3 [p9, p66, p108] ok124
def p125 : ℕ := 6 * [p1, p43, p108].prod + 1
def L126 : List ℕ := p125 :: L125
theorem ok125 : chk L125 6 5 [p1, p43, p108] = true := by decide +kernel
theorem G126 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L126 :=
  stp S h6 h12 L125 (G125 S h6 h12) 6 5 [p1, p43, p108] ok125
def p126 : ℕ := 6 * [p46, p121].prod + 1
def L127 : List ℕ := p126 :: L126
theorem ok126 : chk L126 6 2 [p46, p121] = true := by decide +kernel
theorem G127 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L127 :=
  stp S h6 h12 L126 (G126 S h6 h12) 6 2 [p46, p121] ok126
def p127 : ℕ := 12 * [p44, p106].prod + 1
def L128 : List ℕ := p127 :: L127
theorem ok127 : chk L127 12 2 [p44, p106] = true := by decide +kernel
theorem G128 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L128 :=
  stp S h6 h12 L127 (G127 S h6 h12) 12 2 [p44, p106] ok127
def p128 : ℕ := 6 * [p13, p115].prod + 1
def L129 : List ℕ := p128 :: L128
theorem ok128 : chk L128 6 11 [p13, p115] = true := by decide +kernel
theorem G129 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L129 :=
  stp S h6 h12 L128 (G128 S h6 h12) 6 11 [p13, p115] ok128
def p129 : ℕ := 6 * [p6, p10, p78].prod + 1
def L130 : List ℕ := p129 :: L129
theorem ok129 : chk L129 6 2 [p6, p10, p78] = true := by decide +kernel
theorem G130 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L130 :=
  stp S h6 h12 L129 (G129 S h6 h12) 6 2 [p6, p10, p78] ok129
def p130 : ℕ := 12 * [p39, p40, p106].prod + 1
def L131 : List ℕ := p130 :: L130
theorem ok130 : chk L130 12 2 [p39, p40, p106] = true := by decide +kernel
theorem G131 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L131 :=
  stp S h6 h12 L130 (G130 S h6 h12) 12 2 [p39, p40, p106] ok130
def p131 : ℕ := 12 * [p5, p54, p118].prod + 1
def L132 : List ℕ := p131 :: L131
theorem ok131 : chk L131 12 2 [p5, p54, p118] = true := by decide +kernel
theorem G132 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L132 :=
  stp S h6 h12 L131 (G131 S h6 h12) 12 2 [p5, p54, p118] ok131
def p132 : ℕ := 6 * [p43, p69, p85].prod + 1
def L133 : List ℕ := p132 :: L132
theorem ok132 : chk L132 6 5 [p43, p69, p85] = true := by decide +kernel
theorem G133 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L133 :=
  stp S h6 h12 L132 (G132 S h6 h12) 6 5 [p43, p69, p85] ok132
def p133 : ℕ := 6 * [p29, p46, p107].prod + 1
def L134 : List ℕ := p133 :: L133
theorem ok133 : chk L133 6 2 [p29, p46, p107] = true := by decide +kernel
theorem G134 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L134 :=
  stp S h6 h12 L133 (G133 S h6 h12) 6 2 [p29, p46, p107] ok133
def p134 : ℕ := 12 * [p29, p61, p97].prod + 1
def L135 : List ℕ := p134 :: L134
theorem ok134 : chk L134 12 2 [p29, p61, p97] = true := by decide +kernel
theorem G135 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L135 :=
  stp S h6 h12 L134 (G134 S h6 h12) 12 2 [p29, p61, p97] ok134
def p135 : ℕ := 6 * [p0, p71, p76].prod + 1
def L136 : List ℕ := p135 :: L135
theorem ok135 : chk L135 6 3 [p0, p71, p76] = true := by decide +kernel
theorem G136 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L136 :=
  stp S h6 h12 L135 (G135 S h6 h12) 6 3 [p0, p71, p76] ok135
def p136 : ℕ := 12 * [p31, p60, p100].prod + 1
def L137 : List ℕ := p136 :: L136
theorem ok136 : chk L136 12 5 [p31, p60, p100] = true := by decide +kernel
theorem G137 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L137 :=
  stp S h6 h12 L136 (G136 S h6 h12) 12 5 [p31, p60, p100] ok136
def p137 : ℕ := 6 * [p36, p51, p115].prod + 1
def L138 : List ℕ := p137 :: L137
theorem ok137 : chk L137 6 3 [p36, p51, p115] = true := by decide +kernel
theorem G138 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L138 :=
  stp S h6 h12 L137 (G137 S h6 h12) 6 3 [p36, p51, p115] ok137
def p138 : ℕ := 12 * [p17, p47, p116].prod + 1
def L139 : List ℕ := p138 :: L138
theorem ok138 : chk L138 12 5 [p17, p47, p116] = true := by decide +kernel
theorem G139 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L139 :=
  stp S h6 h12 L138 (G138 S h6 h12) 12 5 [p17, p47, p116] ok138
def p139 : ℕ := 12 * [p7, p50, p129].prod + 1
def L140 : List ℕ := p139 :: L139
theorem ok139 : chk L139 12 7 [p7, p50, p129] = true := by decide +kernel
theorem G140 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L140 :=
  stp S h6 h12 L139 (G139 S h6 h12) 12 7 [p7, p50, p129] ok139
def p140 : ℕ := 12 * [p28, p55, p82].prod + 1
def L141 : List ℕ := p140 :: L140
theorem ok140 : chk L140 12 2 [p28, p55, p82] = true := by decide +kernel
theorem G141 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L141 :=
  stp S h6 h12 L140 (G140 S h6 h12) 12 2 [p28, p55, p82] ok140
def p141 : ℕ := 6 * [p44, p65, p134].prod + 1
def L142 : List ℕ := p141 :: L141
theorem ok141 : chk L141 6 3 [p44, p65, p134] = true := by decide +kernel
theorem G142 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L142 :=
  stp S h6 h12 L141 (G141 S h6 h12) 6 3 [p44, p65, p134] ok141
def p142 : ℕ := 12 * [p38, p49, p78].prod + 1
def L143 : List ℕ := p142 :: L142
theorem ok142 : chk L142 12 6 [p38, p49, p78] = true := by decide +kernel
theorem G143 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L143 :=
  stp S h6 h12 L142 (G142 S h6 h12) 12 6 [p38, p49, p78] ok142
def p143 : ℕ := 6 * [p20, p60, p105].prod + 1
def L144 : List ℕ := p143 :: L143
theorem ok143 : chk L143 6 13 [p20, p60, p105] = true := by decide +kernel
theorem G144 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L144 :=
  stp S h6 h12 L143 (G143 S h6 h12) 6 13 [p20, p60, p105] ok143
def p144 : ℕ := 12 * [p29, p47, p112].prod + 1
def L145 : List ℕ := p144 :: L144
theorem ok144 : chk L144 12 5 [p29, p47, p112] = true := by decide +kernel
theorem G145 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L145 :=
  stp S h6 h12 L144 (G144 S h6 h12) 12 5 [p29, p47, p112] ok144
def p145 : ℕ := 12 * [p5, p44, p103].prod + 1
def L146 : List ℕ := p145 :: L145
theorem ok145 : chk L145 12 6 [p5, p44, p103] = true := by decide +kernel
theorem G146 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L146 :=
  stp S h6 h12 L145 (G145 S h6 h12) 12 6 [p5, p44, p103] ok145
def p146 : ℕ := 12 * [p54, p67, p90].prod + 1
def L147 : List ℕ := p146 :: L146
theorem ok146 : chk L146 12 2 [p54, p67, p90] = true := by decide +kernel
theorem G147 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L147 :=
  stp S h6 h12 L146 (G146 S h6 h12) 12 2 [p54, p67, p90] ok146
def p147 : ℕ := 6 * [p7, p10, p127].prod + 1
def L148 : List ℕ := p147 :: L147
theorem ok147 : chk L147 6 5 [p7, p10, p127] = true := by decide +kernel
theorem G148 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L148 :=
  stp S h6 h12 L147 (G147 S h6 h12) 6 5 [p7, p10, p127] ok147
def p148 : ℕ := 6 * [p16, p69, p103].prod + 1
def L149 : List ℕ := p148 :: L148
theorem ok148 : chk L148 6 3 [p16, p69, p103] = true := by decide +kernel
theorem G149 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L149 :=
  stp S h6 h12 L148 (G148 S h6 h12) 6 3 [p16, p69, p103] ok148
def p149 : ℕ := 12 * [p33, p144].prod + 1
def L150 : List ℕ := p149 :: L149
theorem ok149 : chk L149 12 5 [p33, p144] = true := by decide +kernel
theorem G150 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L150 :=
  stp S h6 h12 L149 (G149 S h6 h12) 12 5 [p33, p144] ok149
def p150 : ℕ := 6 * [p1, p49, p114].prod + 1
def L151 : List ℕ := p150 :: L150
theorem ok150 : chk L150 6 3 [p1, p49, p114] = true := by decide +kernel
theorem G151 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L151 :=
  stp S h6 h12 L150 (G150 S h6 h12) 6 3 [p1, p49, p114] ok150
def p151 : ℕ := 12 * [p2, p24, p143].prod + 1
def L152 : List ℕ := p151 :: L151
theorem ok151 : chk L151 12 7 [p2, p24, p143] = true := by decide +kernel
theorem G152 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L152 :=
  stp S h6 h12 L151 (G151 S h6 h12) 12 7 [p2, p24, p143] ok151
def p152 : ℕ := 12 * [p36, p52, p121].prod + 1
def L153 : List ℕ := p152 :: L152
theorem ok152 : chk L152 12 2 [p36, p52, p121] = true := by decide +kernel
theorem G153 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L153 :=
  stp S h6 h12 L152 (G152 S h6 h12) 12 2 [p36, p52, p121] ok152
def p153 : ℕ := 12 * [p14, p63, p91].prod + 1
def L154 : List ℕ := p153 :: L153
theorem ok153 : chk L153 12 2 [p14, p63, p91] = true := by decide +kernel
theorem G154 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L154 :=
  stp S h6 h12 L153 (G153 S h6 h12) 12 2 [p14, p63, p91] ok153
def p154 : ℕ := 12 * [p41, p51, p94].prod + 1
def L155 : List ℕ := p154 :: L154
theorem ok154 : chk L154 12 2 [p41, p51, p94] = true := by decide +kernel
theorem G155 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L155 :=
  stp S h6 h12 L154 (G154 S h6 h12) 12 2 [p41, p51, p94] ok154
def p155 : ℕ := 12 * [p29, p41, p123].prod + 1
def L156 : List ℕ := p155 :: L155
theorem ok155 : chk L155 12 2 [p29, p41, p123] = true := by decide +kernel
theorem G156 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L156 :=
  stp S h6 h12 L155 (G155 S h6 h12) 12 2 [p29, p41, p123] ok155
def p156 : ℕ := 6 * [p55, p137].prod + 1
def L157 : List ℕ := p156 :: L156
theorem ok156 : chk L156 6 3 [p55, p137] = true := by decide +kernel
theorem G157 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L157 :=
  stp S h6 h12 L156 (G156 S h6 h12) 6 3 [p55, p137] ok156
def p157 : ℕ := 12 * [p0, p32, p109].prod + 1
def L158 : List ℕ := p157 :: L157
theorem ok157 : chk L157 12 2 [p0, p32, p109] = true := by decide +kernel
theorem G158 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L158 :=
  stp S h6 h12 L157 (G157 S h6 h12) 12 2 [p0, p32, p109] ok157
def p158 : ℕ := 12 * [p36, p146].prod + 1
def L159 : List ℕ := p158 :: L158
theorem ok158 : chk L158 12 6 [p36, p146] = true := by decide +kernel
theorem G159 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L159 :=
  stp S h6 h12 L158 (G158 S h6 h12) 12 6 [p36, p146] ok158
def p159 : ℕ := 6 * [p19, p58, p139].prod + 1
def L160 : List ℕ := p159 :: L159
theorem ok159 : chk L159 6 2 [p19, p58, p139] = true := by decide +kernel
theorem G160 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L160 :=
  stp S h6 h12 L159 (G159 S h6 h12) 6 2 [p19, p58, p139] ok159
def p160 : ℕ := 6 * [p33, p64, p100].prod + 1
def L161 : List ℕ := p160 :: L160
theorem ok160 : chk L160 6 2 [p33, p64, p100] = true := by decide +kernel
theorem G161 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L161 :=
  stp S h6 h12 L160 (G160 S h6 h12) 6 2 [p33, p64, p100] ok160
def p161 : ℕ := 12 * [p45, p145].prod + 1
def L162 : List ℕ := p161 :: L161
theorem ok161 : chk L161 12 2 [p45, p145] = true := by decide +kernel
theorem G162 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L162 :=
  stp S h6 h12 L161 (G161 S h6 h12) 12 2 [p45, p145] ok161
def p162 : ℕ := 12 * [p17, p57, p89].prod + 1
def L163 : List ℕ := p162 :: L162
theorem ok162 : chk L162 12 2 [p17, p57, p89] = true := by decide +kernel
theorem G163 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L163 :=
  stp S h6 h12 L162 (G162 S h6 h12) 12 2 [p17, p57, p89] ok162
def p163 : ℕ := 12 * [p31, p57, p148].prod + 1
def L164 : List ℕ := p163 :: L163
theorem ok163 : chk L163 12 2 [p31, p57, p148] = true := by decide +kernel
theorem G164 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L164 :=
  stp S h6 h12 L163 (G163 S h6 h12) 12 2 [p31, p57, p148] ok163
def p164 : ℕ := 12 * [p52, p73, p96].prod + 1
def L165 : List ℕ := p164 :: L164
theorem ok164 : chk L164 12 5 [p52, p73, p96] = true := by decide +kernel
theorem G165 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L165 :=
  stp S h6 h12 L164 (G164 S h6 h12) 12 5 [p52, p73, p96] ok164
def p165 : ℕ := 6 * [p22, p67, p94].prod + 1
def L166 : List ℕ := p165 :: L165
theorem ok165 : chk L165 6 3 [p22, p67, p94] = true := by decide +kernel
theorem G166 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L166 :=
  stp S h6 h12 L165 (G165 S h6 h12) 6 3 [p22, p67, p94] ok165
def p166 : ℕ := 6 * [p40, p54, p107].prod + 1
def L167 : List ℕ := p166 :: L166
theorem ok166 : chk L166 6 3 [p40, p54, p107] = true := by decide +kernel
theorem G167 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L167 :=
  stp S h6 h12 L166 (G166 S h6 h12) 6 3 [p40, p54, p107] ok166
def p167 : ℕ := 12 * [p13, p64, p103].prod + 1
def L168 : List ℕ := p167 :: L167
theorem ok167 : chk L167 12 2 [p13, p64, p103] = true := by decide +kernel
theorem G168 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L168 :=
  stp S h6 h12 L167 (G167 S h6 h12) 12 2 [p13, p64, p103] ok167
def p168 : ℕ := 6 * [p7, p48, p157].prod + 1
def L169 : List ℕ := p168 :: L168
theorem ok168 : chk L168 6 3 [p7, p48, p157] = true := by decide +kernel
theorem G169 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L169 :=
  stp S h6 h12 L168 (G168 S h6 h12) 6 3 [p7, p48, p157] ok168
def p169 : ℕ := 6 * [p36, p70, p144].prod + 1
def L170 : List ℕ := p169 :: L169
theorem ok169 : chk L169 6 3 [p36, p70, p144] = true := by decide +kernel
theorem G170 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L170 :=
  stp S h6 h12 L169 (G169 S h6 h12) 6 3 [p36, p70, p144] ok169
def p170 : ℕ := 12 * [p30, p160].prod + 1
def L171 : List ℕ := p170 :: L170
theorem ok170 : chk L170 12 2 [p30, p160] = true := by decide +kernel
theorem G171 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L171 :=
  stp S h6 h12 L170 (G170 S h6 h12) 12 2 [p30, p160] ok170
def p171 : ℕ := 12 * [p15, p62, p79].prod + 1
def L172 : List ℕ := p171 :: L171
theorem ok171 : chk L171 12 2 [p15, p62, p79] = true := by decide +kernel
theorem G172 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L172 :=
  stp S h6 h12 L171 (G171 S h6 h12) 12 2 [p15, p62, p79] ok171
def p172 : ℕ := 12 * [p52, p54, p117].prod + 1
def L173 : List ℕ := p172 :: L172
theorem ok172 : chk L172 12 6 [p52, p54, p117] = true := by decide +kernel
theorem G173 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L173 :=
  stp S h6 h12 L172 (G172 S h6 h12) 12 6 [p52, p54, p117] ok172
def p173 : ℕ := 12 * [p26, p45, p83].prod + 1
def L174 : List ℕ := p173 :: L173
theorem ok173 : chk L173 12 2 [p26, p45, p83] = true := by decide +kernel
theorem G174 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L174 :=
  stp S h6 h12 L173 (G173 S h6 h12) 12 2 [p26, p45, p83] ok173
def p174 : ℕ := 12 * [p11, p159].prod + 1
def L175 : List ℕ := p174 :: L174
theorem ok174 : chk L174 12 2 [p11, p159] = true := by decide +kernel
theorem G175 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L175 :=
  stp S h6 h12 L174 (G174 S h6 h12) 12 2 [p11, p159] ok174
def p175 : ℕ := 6 * [p12, p169].prod + 1
def L176 : List ℕ := p175 :: L175
theorem ok175 : chk L175 6 2 [p12, p169] = true := by decide +kernel
theorem G176 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L176 :=
  stp S h6 h12 L175 (G175 S h6 h12) 6 2 [p12, p169] ok175
def p176 : ℕ := 12 * [p6, p21, p158].prod + 1
def L177 : List ℕ := p176 :: L176
theorem ok176 : chk L176 12 11 [p6, p21, p158] = true := by decide +kernel
theorem G177 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L177 :=
  stp S h6 h12 L176 (G176 S h6 h12) 12 11 [p6, p21, p158] ok176
def p177 : ℕ := 6 * [p24, p33, p145].prod + 1
def L178 : List ℕ := p177 :: L177
theorem ok177 : chk L177 6 2 [p24, p33, p145] = true := by decide +kernel
theorem G178 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L178 :=
  stp S h6 h12 L177 (G177 S h6 h12) 6 2 [p24, p33, p145] ok177
def p178 : ℕ := 12 * [p4, p51, p108].prod + 1
def L179 : List ℕ := p178 :: L178
theorem ok178 : chk L178 12 2 [p4, p51, p108] = true := by decide +kernel
theorem G179 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L179 :=
  stp S h6 h12 L178 (G178 S h6 h12) 12 2 [p4, p51, p108] ok178
def p179 : ℕ := 12 * [p28, p33, p127].prod + 1
def L180 : List ℕ := p179 :: L179
theorem ok179 : chk L179 12 2 [p28, p33, p127] = true := by decide +kernel
theorem G180 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L180 :=
  stp S h6 h12 L179 (G179 S h6 h12) 12 2 [p28, p33, p127] ok179
def p180 : ℕ := 6 * [p8, p48, p139].prod + 1
def L181 : List ℕ := p180 :: L180
theorem ok180 : chk L180 6 2 [p8, p48, p139] = true := by decide +kernel
theorem G181 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L181 :=
  stp S h6 h12 L180 (G180 S h6 h12) 6 2 [p8, p48, p139] ok180
def p181 : ℕ := 6 * [p19, p172].prod + 1
def L182 : List ℕ := p181 :: L181
theorem ok181 : chk L181 6 3 [p19, p172] = true := by decide +kernel
theorem G182 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L182 :=
  stp S h6 h12 L181 (G181 S h6 h12) 6 3 [p19, p172] ok181
def p182 : ℕ := 12 * [p4, p180].prod + 1
def L183 : List ℕ := p182 :: L182
theorem ok182 : chk L182 12 2 [p4, p180] = true := by decide +kernel
theorem G183 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L183 :=
  stp S h6 h12 L182 (G182 S h6 h12) 12 2 [p4, p180] ok182
def p183 : ℕ := 12 * [p11, p30, p84].prod + 1
def L184 : List ℕ := p183 :: L183
theorem ok183 : chk L183 12 5 [p11, p30, p84] = true := by decide +kernel
theorem G184 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L184 :=
  stp S h6 h12 L183 (G183 S h6 h12) 12 5 [p11, p30, p84] ok183
def p184 : ℕ := 12 * [p19, p56, p105].prod + 1
def L185 : List ℕ := p184 :: L184
theorem ok184 : chk L184 12 2 [p19, p56, p105] = true := by decide +kernel
theorem G185 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L185 :=
  stp S h6 h12 L184 (G184 S h6 h12) 12 2 [p19, p56, p105] ok184
def p185 : ℕ := 6 * [p30, p51, p160].prod + 1
def L186 : List ℕ := p185 :: L185
theorem ok185 : chk L185 6 2 [p30, p51, p160] = true := by decide +kernel
theorem G186 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L186 :=
  stp S h6 h12 L185 (G185 S h6 h12) 6 2 [p30, p51, p160] ok185
def p186 : ℕ := 6 * [p0, p154].prod + 1
def L187 : List ℕ := p186 :: L186
theorem ok186 : chk L186 6 2 [p0, p154] = true := by decide +kernel
theorem G187 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L187 :=
  stp S h6 h12 L186 (G186 S h6 h12) 6 2 [p0, p154] ok186
def p187 : ℕ := 12 * [p39, p73, p82].prod + 1
def L188 : List ℕ := p187 :: L187
theorem ok187 : chk L187 12 6 [p39, p73, p82] = true := by decide +kernel
theorem G188 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L188 :=
  stp S h6 h12 L187 (G187 S h6 h12) 12 6 [p39, p73, p82] ok187
def p188 : ℕ := 6 * [p6, p40, p144].prod + 1
def L189 : List ℕ := p188 :: L188
theorem ok188 : chk L188 6 2 [p6, p40, p144] = true := by decide +kernel
theorem G189 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L189 :=
  stp S h6 h12 L188 (G188 S h6 h12) 6 2 [p6, p40, p144] ok188
def p189 : ℕ := 6 * [p24, p26, p154].prod + 1
def L190 : List ℕ := p189 :: L189
theorem ok189 : chk L189 6 7 [p24, p26, p154] = true := by decide +kernel
theorem G190 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L190 :=
  stp S h6 h12 L189 (G189 S h6 h12) 6 7 [p24, p26, p154] ok189
def p190 : ℕ := 12 * [p31, p55, p91].prod + 1
def L191 : List ℕ := p190 :: L190
theorem ok190 : chk L190 12 7 [p31, p55, p91] = true := by decide +kernel
theorem G191 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L191 :=
  stp S h6 h12 L190 (G190 S h6 h12) 12 7 [p31, p55, p91] ok190
def p191 : ℕ := 6 * [p28, p48, p131].prod + 1
def L192 : List ℕ := p191 :: L191
theorem ok191 : chk L191 6 11 [p28, p48, p131] = true := by decide +kernel
theorem G192 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L192 :=
  stp S h6 h12 L191 (G191 S h6 h12) 6 11 [p28, p48, p131] ok191
def p192 : ℕ := 6 * [p29, p178].prod + 1
def L193 : List ℕ := p192 :: L192
theorem ok192 : chk L192 6 13 [p29, p178] = true := by decide +kernel
theorem G193 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L193 :=
  stp S h6 h12 L192 (G192 S h6 h12) 6 13 [p29, p178] ok192
def p193 : ℕ := 6 * [p14, p39, p154].prod + 1
def L194 : List ℕ := p193 :: L193
theorem ok193 : chk L193 6 3 [p14, p39, p154] = true := by decide +kernel
theorem G194 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L194 :=
  stp S h6 h12 L193 (G193 S h6 h12) 6 3 [p14, p39, p154] ok193
def p194 : ℕ := 6 * [p30, p43, p132].prod + 1
def L195 : List ℕ := p194 :: L194
theorem ok194 : chk L194 6 3 [p30, p43, p132] = true := by decide +kernel
theorem G195 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L195 :=
  stp S h6 h12 L194 (G194 S h6 h12) 6 3 [p30, p43, p132] ok194
def p195 : ℕ := 6 * [p22, p39, p91].prod + 1
def L196 : List ℕ := p195 :: L195
theorem ok195 : chk L195 6 3 [p22, p39, p91] = true := by decide +kernel
theorem G196 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L196 :=
  stp S h6 h12 L195 (G195 S h6 h12) 6 3 [p22, p39, p91] ok195
def p196 : ℕ := 6 * [p15, p29, p194].prod + 1
def L197 : List ℕ := p196 :: L196
theorem ok196 : chk L196 6 2 [p15, p29, p194] = true := by decide +kernel
theorem G197 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L197 :=
  stp S h6 h12 L196 (G196 S h6 h12) 6 2 [p15, p29, p194] ok196
def p197 : ℕ := 6 * [p60, p66, p87].prod + 1
def L198 : List ℕ := p197 :: L197
theorem ok197 : chk L197 6 2 [p60, p66, p87] = true := by decide +kernel
theorem G198 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L198 :=
  stp S h6 h12 L197 (G197 S h6 h12) 6 2 [p60, p66, p87] ok197
def p198 : ℕ := 12 * [p41, p181].prod + 1
def L199 : List ℕ := p198 :: L198
theorem ok198 : chk L198 12 2 [p41, p181] = true := by decide +kernel
theorem G199 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L199 :=
  stp S h6 h12 L198 (G198 S h6 h12) 12 2 [p41, p181] ok198
def p199 : ℕ := 12 * [p23, p32, p159].prod + 1
def L200 : List ℕ := p199 :: L199
theorem ok199 : chk L199 12 5 [p23, p32, p159] = true := by decide +kernel
theorem G200 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L200 :=
  stp S h6 h12 L199 (G199 S h6 h12) 12 5 [p23, p32, p159] ok199
def p200 : ℕ := 12 * [p22, p162].prod + 1
def L201 : List ℕ := p200 :: L200
theorem ok200 : chk L200 12 6 [p22, p162] = true := by decide +kernel
theorem G201 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L201 :=
  stp S h6 h12 L200 (G200 S h6 h12) 12 6 [p22, p162] ok200
def p201 : ℕ := 12 * [p2, p35, p149].prod + 1
def L202 : List ℕ := p201 :: L201
theorem ok201 : chk L201 12 5 [p2, p35, p149] = true := by decide +kernel
theorem G202 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L202 :=
  stp S h6 h12 L201 (G201 S h6 h12) 12 5 [p2, p35, p149] ok201
def p202 : ℕ := 6 * [p8, p49, p101].prod + 1
def L203 : List ℕ := p202 :: L202
theorem ok202 : chk L202 6 3 [p8, p49, p101] = true := by decide +kernel
theorem G203 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L203 :=
  stp S h6 h12 L202 (G202 S h6 h12) 6 3 [p8, p49, p101] ok202
def p203 : ℕ := 6 * [p33, p60, p136].prod + 1
def L204 : List ℕ := p203 :: L203
theorem ok203 : chk L203 6 3 [p33, p60, p136] = true := by decide +kernel
theorem G204 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L204 :=
  stp S h6 h12 L203 (G203 S h6 h12) 6 3 [p33, p60, p136] ok203
def p204 : ℕ := 6 * [p4, p61, p129].prod + 1
def L205 : List ℕ := p204 :: L204
theorem ok204 : chk L204 6 3 [p4, p61, p129] = true := by decide +kernel
theorem G205 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L205 :=
  stp S h6 h12 L204 (G204 S h6 h12) 6 3 [p4, p61, p129] ok204
def p205 : ℕ := 6 * [p50, p60, p76].prod + 1
def L206 : List ℕ := p205 :: L205
theorem ok205 : chk L205 6 2 [p50, p60, p76] = true := by decide +kernel
theorem G206 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L206 :=
  stp S h6 h12 L205 (G205 S h6 h12) 6 2 [p50, p60, p76] ok205
def p206 : ℕ := 12 * [p16, p54, p122].prod + 1
def L207 : List ℕ := p206 :: L206
theorem ok206 : chk L206 12 2 [p16, p54, p122] = true := by decide +kernel
theorem G207 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L207 :=
  stp S h6 h12 L206 (G206 S h6 h12) 12 2 [p16, p54, p122] ok206
def p207 : ℕ := 6 * [p4, p68, p103].prod + 1
def L208 : List ℕ := p207 :: L207
theorem ok207 : chk L207 6 3 [p4, p68, p103] = true := by decide +kernel
theorem G208 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L208 :=
  stp S h6 h12 L207 (G207 S h6 h12) 6 3 [p4, p68, p103] ok207
def p208 : ℕ := 6 * [p28, p65, p91].prod + 1
def L209 : List ℕ := p208 :: L208
theorem ok208 : chk L208 6 2 [p28, p65, p91] = true := by decide +kernel
theorem G209 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L209 :=
  stp S h6 h12 L208 (G208 S h6 h12) 6 2 [p28, p65, p91] ok208
def p209 : ℕ := 12 * [p7, p52, p142].prod + 1
def L210 : List ℕ := p209 :: L209
theorem ok209 : chk L209 12 2 [p7, p52, p142] = true := by decide +kernel
theorem G210 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L210 :=
  stp S h6 h12 L209 (G209 S h6 h12) 12 2 [p7, p52, p142] ok209
def p210 : ℕ := 12 * [p41, p44, p183].prod + 1
def L211 : List ℕ := p210 :: L210
theorem ok210 : chk L210 12 2 [p41, p44, p183] = true := by decide +kernel
theorem G211 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L211 :=
  stp S h6 h12 L210 (G210 S h6 h12) 12 2 [p41, p44, p183] ok210
def p211 : ℕ := 12 * [p9, p58, p177].prod + 1
def L212 : List ℕ := p211 :: L211
theorem ok211 : chk L211 12 2 [p9, p58, p177] = true := by decide +kernel
theorem G212 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L212 :=
  stp S h6 h12 L211 (G211 S h6 h12) 12 2 [p9, p58, p177] ok211
def p212 : ℕ := 12 * [p22, p197].prod + 1
def L213 : List ℕ := p212 :: L212
theorem ok212 : chk L212 12 2 [p22, p197] = true := by decide +kernel
theorem G213 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L213 :=
  stp S h6 h12 L212 (G212 S h6 h12) 12 2 [p22, p197] ok212
def p213 : ℕ := 12 * [p3, p70, p95].prod + 1
def L214 : List ℕ := p213 :: L213
theorem ok213 : chk L213 12 5 [p3, p70, p95] = true := by decide +kernel
theorem G214 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L214 :=
  stp S h6 h12 L213 (G213 S h6 h12) 12 5 [p3, p70, p95] ok213
def p214 : ℕ := 12 * [p32, p51, p172].prod + 1
def L215 : List ℕ := p214 :: L214
theorem ok214 : chk L214 12 2 [p32, p51, p172] = true := by decide +kernel
theorem G215 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L215 :=
  stp S h6 h12 L214 (G214 S h6 h12) 12 2 [p32, p51, p172] ok214
def p215 : ℕ := 12 * [p37, p202].prod + 1
def L216 : List ℕ := p215 :: L215
theorem ok215 : chk L215 12 2 [p37, p202] = true := by decide +kernel
theorem G216 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L216 :=
  stp S h6 h12 L215 (G215 S h6 h12) 12 2 [p37, p202] ok215
def p216 : ℕ := 6 * [p52, p61, p117].prod + 1
def L217 : List ℕ := p216 :: L216
theorem ok216 : chk L216 6 22 [p52, p61, p117] = true := by decide +kernel
theorem G217 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L217 :=
  stp S h6 h12 L216 (G216 S h6 h12) 6 22 [p52, p61, p117] ok216
def p217 : ℕ := 6 * [p2, p4, p207].prod + 1
def L218 : List ℕ := p217 :: L217
theorem ok217 : chk L217 6 3 [p2, p4, p207] = true := by decide +kernel
theorem G218 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L218 :=
  stp S h6 h12 L217 (G217 S h6 h12) 6 3 [p2, p4, p207] ok217
def p218 : ℕ := 6 * [p35, p45, p145].prod + 1
def L219 : List ℕ := p218 :: L218
theorem ok218 : chk L218 6 2 [p35, p45, p145] = true := by decide +kernel
theorem G219 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L219 :=
  stp S h6 h12 L218 (G218 S h6 h12) 6 2 [p35, p45, p145] ok218
def p219 : ℕ := 6 * [p31, p53, p182].prod + 1
def L220 : List ℕ := p219 :: L219
theorem ok219 : chk L219 6 3 [p31, p53, p182] = true := by decide +kernel
theorem G220 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L220 :=
  stp S h6 h12 L219 (G219 S h6 h12) 6 3 [p31, p53, p182] ok219
def p220 : ℕ := 12 * [p16, p54, p186].prod + 1
def L221 : List ℕ := p220 :: L220
theorem ok220 : chk L220 12 2 [p16, p54, p186] = true := by decide +kernel
theorem G221 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L221 :=
  stp S h6 h12 L220 (G220 S h6 h12) 12 2 [p16, p54, p186] ok220
def p221 : ℕ := 6 * [p21, p67, p91].prod + 1
def L222 : List ℕ := p221 :: L221
theorem ok221 : chk L221 6 3 [p21, p67, p91] = true := by decide +kernel
theorem G222 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L222 :=
  stp S h6 h12 L221 (G221 S h6 h12) 6 3 [p21, p67, p91] ok221
def p222 : ℕ := 6 * [p28, p50, p125].prod + 1
def L223 : List ℕ := p222 :: L222
theorem ok222 : chk L222 6 3 [p28, p50, p125] = true := by decide +kernel
theorem G223 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L223 :=
  stp S h6 h12 L222 (G222 S h6 h12) 6 3 [p28, p50, p125] ok222
def p223 : ℕ := 12 * [p6, p213].prod + 1
def L224 : List ℕ := p223 :: L223
theorem ok223 : chk L223 12 2 [p6, p213] = true := by decide +kernel
theorem G224 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L224 :=
  stp S h6 h12 L223 (G223 S h6 h12) 12 2 [p6, p213] ok223
def p224 : ℕ := 6 * [p31, p64, p177].prod + 1
def L225 : List ℕ := p224 :: L224
theorem ok224 : chk L224 6 10 [p31, p64, p177] = true := by decide +kernel
theorem G225 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L225 :=
  stp S h6 h12 L224 (G224 S h6 h12) 6 10 [p31, p64, p177] ok224
def p225 : ℕ := 6 * [p24, p33, p102].prod + 1
def L226 : List ℕ := p225 :: L225
theorem ok225 : chk L225 6 5 [p24, p33, p102] = true := by decide +kernel
theorem G226 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L226 :=
  stp S h6 h12 L225 (G225 S h6 h12) 6 5 [p24, p33, p102] ok225
def p226 : ℕ := 6 * [p12, p35, p112].prod + 1
def L227 : List ℕ := p226 :: L226
theorem ok226 : chk L226 6 5 [p12, p35, p112] = true := by decide +kernel
theorem G227 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L227 :=
  stp S h6 h12 L226 (G226 S h6 h12) 6 5 [p12, p35, p112] ok226
def p227 : ℕ := 6 * [p31, p192].prod + 1
def L228 : List ℕ := p227 :: L227
theorem ok227 : chk L227 6 3 [p31, p192] = true := by decide +kernel
theorem G228 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L228 :=
  stp S h6 h12 L227 (G227 S h6 h12) 6 3 [p31, p192] ok227
def p228 : ℕ := 6 * [p0, p25, p181].prod + 1
def L229 : List ℕ := p228 :: L228
theorem ok228 : chk L228 6 5 [p0, p25, p181] = true := by decide +kernel
theorem G229 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L229 :=
  stp S h6 h12 L228 (G228 S h6 h12) 6 5 [p0, p25, p181] ok228
def p229 : ℕ := 12 * [p3, p195].prod + 1
def L230 : List ℕ := p229 :: L229
theorem ok229 : chk L229 12 5 [p3, p195] = true := by decide +kernel
theorem G230 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L230 :=
  stp S h6 h12 L229 (G229 S h6 h12) 12 5 [p3, p195] ok229
def p230 : ℕ := 6 * [p24, p217].prod + 1
def L231 : List ℕ := p230 :: L230
theorem ok230 : chk L230 6 3 [p24, p217] = true := by decide +kernel
theorem G231 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L231 :=
  stp S h6 h12 L230 (G230 S h6 h12) 6 3 [p24, p217] ok230
def p231 : ℕ := 6 * [p3, p13, p108].prod + 1
def L232 : List ℕ := p231 :: L231
theorem ok231 : chk L231 6 3 [p3, p13, p108] = true := by decide +kernel
theorem G232 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L232 :=
  stp S h6 h12 L231 (G231 S h6 h12) 6 3 [p3, p13, p108] ok231
def p232 : ℕ := 6 * [p11, p178].prod + 1
def L233 : List ℕ := p232 :: L232
theorem ok232 : chk L232 6 3 [p11, p178] = true := by decide +kernel
theorem G233 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L233 :=
  stp S h6 h12 L232 (G232 S h6 h12) 6 3 [p11, p178] ok232
def p233 : ℕ := 6 * [p27, p42, p168].prod + 1
def L234 : List ℕ := p233 :: L233
theorem ok233 : chk L233 6 3 [p27, p42, p168] = true := by decide +kernel
theorem G234 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L234 :=
  stp S h6 h12 L233 (G233 S h6 h12) 6 3 [p27, p42, p168] ok233
def p234 : ℕ := 12 * [p24, p39, p183].prod + 1
def L235 : List ℕ := p234 :: L234
theorem ok234 : chk L234 12 2 [p24, p39, p183] = true := by decide +kernel
theorem G235 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L235 :=
  stp S h6 h12 L234 (G234 S h6 h12) 12 2 [p24, p39, p183] ok234
def p235 : ℕ := 6 * [p8, p11, p231].prod + 1
def L236 : List ℕ := p235 :: L235
theorem ok235 : chk L235 6 3 [p8, p11, p231] = true := by decide +kernel
theorem G236 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L236 :=
  stp S h6 h12 L235 (G235 S h6 h12) 6 3 [p8, p11, p231] ok235
def p236 : ℕ := 6 * [p41, p231].prod + 1
def L237 : List ℕ := p236 :: L236
theorem ok236 : chk L236 6 2 [p41, p231] = true := by decide +kernel
theorem G237 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L237 :=
  stp S h6 h12 L236 (G236 S h6 h12) 6 2 [p41, p231] ok236
def p237 : ℕ := 6 * [p7, p11, p146].prod + 1
def L238 : List ℕ := p237 :: L237
theorem ok237 : chk L237 6 6 [p7, p11, p146] = true := by decide +kernel
theorem G238 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L238 :=
  stp S h6 h12 L237 (G237 S h6 h12) 6 6 [p7, p11, p146] ok237
def p238 : ℕ := 12 * [p0, p52, p229].prod + 1
def L239 : List ℕ := p238 :: L238
theorem ok238 : chk L238 12 5 [p0, p52, p229] = true := by decide +kernel
theorem G239 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L239 :=
  stp S h6 h12 L238 (G238 S h6 h12) 12 5 [p0, p52, p229] ok238
def p239 : ℕ := 12 * [p23, p68, p134].prod + 1
def L240 : List ℕ := p239 :: L239
theorem ok239 : chk L239 12 2 [p23, p68, p134] = true := by decide +kernel
theorem G240 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L240 :=
  stp S h6 h12 L239 (G239 S h6 h12) 12 2 [p23, p68, p134] ok239
def p240 : ℕ := 12 * [p35, p70, p78].prod + 1
def L241 : List ℕ := p240 :: L240
theorem ok240 : chk L240 12 2 [p35, p70, p78] = true := by decide +kernel
theorem G241 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L241 :=
  stp S h6 h12 L240 (G240 S h6 h12) 12 2 [p35, p70, p78] ok240
def p241 : ℕ := 12 * [p13, p22, p235].prod + 1
def L242 : List ℕ := p241 :: L241
theorem ok241 : chk L241 12 2 [p13, p22, p235] = true := by decide +kernel
theorem G242 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L242 :=
  stp S h6 h12 L241 (G241 S h6 h12) 12 2 [p13, p22, p235] ok241
def p242 : ℕ := 6 * [p7, p60, p119].prod + 1
def L243 : List ℕ := p242 :: L242
theorem ok242 : chk L242 6 3 [p7, p60, p119] = true := by decide +kernel
theorem G243 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L243 :=
  stp S h6 h12 L242 (G242 S h6 h12) 6 3 [p7, p60, p119] ok242
def p243 : ℕ := 6 * [p43, p224].prod + 1
def L244 : List ℕ := p243 :: L243
theorem ok243 : chk L243 6 5 [p43, p224] = true := by decide +kernel
theorem G244 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L244 :=
  stp S h6 h12 L243 (G243 S h6 h12) 6 5 [p43, p224] ok243
def p244 : ℕ := 12 * [p0, p232].prod + 1
def L245 : List ℕ := p244 :: L244
theorem ok244 : chk L244 12 5 [p0, p232] = true := by decide +kernel
theorem G245 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L245 :=
  stp S h6 h12 L244 (G244 S h6 h12) 12 5 [p0, p232] ok244
def p245 : ℕ := 6 * [p9, p45, p230].prod + 1
def L246 : List ℕ := p245 :: L245
theorem ok245 : chk L245 6 3 [p9, p45, p230] = true := by decide +kernel
theorem G246 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L246 :=
  stp S h6 h12 L245 (G245 S h6 h12) 6 3 [p9, p45, p230] ok245
def p246 : ℕ := 6 * [p41, p59, p137].prod + 1
def L247 : List ℕ := p246 :: L246
theorem ok246 : chk L246 6 3 [p41, p59, p137] = true := by decide +kernel
theorem G247 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L247 :=
  stp S h6 h12 L246 (G246 S h6 h12) 6 3 [p41, p59, p137] ok246
def p247 : ℕ := 6 * [p10, p37, p99].prod + 1
def L248 : List ℕ := p247 :: L247
theorem ok247 : chk L247 6 7 [p10, p37, p99] = true := by decide +kernel
theorem G248 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L248 :=
  stp S h6 h12 L247 (G247 S h6 h12) 6 7 [p10, p37, p99] ok247
def p248 : ℕ := 12 * [p20, p44, p204].prod + 1
def L249 : List ℕ := p248 :: L248
theorem ok248 : chk L248 12 6 [p20, p44, p204] = true := by decide +kernel
theorem G249 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L249 :=
  stp S h6 h12 L248 (G248 S h6 h12) 12 6 [p20, p44, p204] ok248
def p249 : ℕ := 12 * [p20, p59, p88].prod + 1
def L250 : List ℕ := p249 :: L249
theorem ok249 : chk L249 12 10 [p20, p59, p88] = true := by decide +kernel
theorem G250 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L250 :=
  stp S h6 h12 L249 (G249 S h6 h12) 12 10 [p20, p59, p88] ok249
def p250 : ℕ := 12 * [p16, p39, p94].prod + 1
def L251 : List ℕ := p250 :: L250
theorem ok250 : chk L250 12 6 [p16, p39, p94] = true := by decide +kernel
theorem G251 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L251 :=
  stp S h6 h12 L250 (G250 S h6 h12) 12 6 [p16, p39, p94] ok250
def p251 : ℕ := 6 * [p42, p236].prod + 1
def L252 : List ℕ := p251 :: L251
theorem ok251 : chk L251 6 2 [p42, p236] = true := by decide +kernel
theorem G252 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L252 :=
  stp S h6 h12 L251 (G251 S h6 h12) 6 2 [p42, p236] ok251
def p252 : ℕ := 6 * [p24, p32, p122].prod + 1
def L253 : List ℕ := p252 :: L252
theorem ok252 : chk L252 6 2 [p24, p32, p122] = true := by decide +kernel
theorem G253 (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S) : Good S L253 :=
  stp S h6 h12 L252 (G252 S h6 h12) 6 2 [p24, p32, p122] ok252

end CTB

theorem OMA.solution : OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H1_R1.H1 := by
  intro S h6 h12
  refine CTB.finish S _ CTB.L253 (CTB.G253 S h6 h12) ?_
  decide +kernel
