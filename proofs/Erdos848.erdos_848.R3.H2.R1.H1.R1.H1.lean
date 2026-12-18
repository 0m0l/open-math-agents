import OMAReductions.R_Erdos848_erdos_848_R3_H2_R1_H1_R1
import Mathlib

/-! The two bounds follow from a prime-square sieve and a count by complementary divisors. -/

namespace Erdos848H1

open Finset

private theorem square_witness {n : ℕ} (h : ¬ Squarefree n) :
    ∃ p, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, hp, hd⟩

private theorem mul_add_mod (a b m : ℕ) :
    (a * b + 1) % m = ((a % m) * (b % m) + 1) % m := by
  rw [Nat.add_mod, Nat.mul_mod]
  simp [Nat.add_mod]

private theorem cross_mod {a b : ℕ}
    (h : (a % 25 = 7 ∧ b % 25 = 18) ∨ (a % 25 = 18 ∧ b % 25 = 7)) :
    (a * b + 1) % 25 = 2 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [mul_add_mod, ha, hb]

private theorem star_mod {a b : ℕ} (ha : a % 25 = 7 ∨ a % 25 = 18)
    (hb : b % 25 ≠ 7 ∧ b % 25 ≠ 18) : ¬ 25 ∣ a * b + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, mul_add_mod]
  have hb25 := Nat.mod_lt b (by decide : 0 < 25)
  rcases ha with ha | ha <;> rw [ha] <;> interval_cases (b % 25) <;> simp_all

private theorem square_no_dvd {a b p : ℕ} (hp : p.Prime) (hb : p ∣ b) :
    ¬ p * p ∣ a * b + 1 := by
  intro hd
  have h := (Nat.dvd_add_right (dvd_mul_of_dvd_right hb a)).mp ((dvd_mul_left p p).trans hd)
  exact hp.ne_one (Nat.dvd_one.mp h)

private theorem off_modEq {a c b p : ℕ} (hp : p.Prime)
    (ha : p * p ∣ a * b + 1) (hc : p * p ∣ c * b + 1) :
    a ≡ c [MOD p * p] := by
  have cop := (hp.coprime_iff_not_dvd.mpr (fun hb => square_no_dvd hp hb ha)).mul_left
    (hp.coprime_iff_not_dvd.mpr (fun hb => square_no_dvd hp hb ha))
  apply Nat.ModEq.cancel_right_of_coprime cop
  apply Nat.ModEq.add_right_cancel' 1
  exact (Nat.modEq_zero_iff_dvd.mpr ha).trans (Nat.modEq_zero_iff_dvd.mpr hc).symm

private theorem card_interval {S : Finset ℕ} {L U m : ℕ}
    (hS : S ⊆ Icc L U) (hc : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD m]) :
    S.card ≤ (U - L) / m + 1 := by
  suffices h : S.card ≤ (range ((U - L) / m + 1)).card by simpa using h
  apply card_le_card_of_injOn (fun a => (a - L) / m)
  · intro a ha
    have hu := (mem_Icc.mp (hS ha)).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hu L)))
  · intro a ha b hb hab
    obtain ⟨haL, _⟩ := mem_Icc.mp (hS ha)
    obtain ⟨hbL, _⟩ := mem_Icc.mp (hS hb)
    have h := hc a ha b hb
    have hsub : a - L ≡ b - L [MOD m] := Nat.ModEq.sub haL hbL h (Nat.ModEq.refl L)
    have h1 := Nat.mod_add_div (a - L) m
    have h2 := Nat.mod_add_div (b - L) m
    change (a - L) / m = (b - L) / m at hab
    rw [show (a - L) % m = (b - L) % m from hsub, hab] at h1
    omega

/- Unitary divisor coding for roots and complementary divisors. -/
private theorem coprime_factor_ext {a c a' c' : ℕ}
    (pos : 0 < a * c) (eq : a * c = a' * c') (ha : a.Coprime c) (ha' : a'.Coprime c')
    (hs : a.primeFactors = a'.primeFactors) : a = a' := by
  have pos' : 0 < a' * c' := eq ▸ pos
  have ac := Nat.pos_of_mul_pos_right pos
  have av := Nat.pos_of_mul_pos_left pos
  have ac' := Nat.pos_of_mul_pos_right pos'
  have av' := Nat.pos_of_mul_pos_left pos'
  have h : a.Coprime c' := (Nat.disjoint_primeFactors (by positivity) (by positivity)).mp
    (hs ▸ ha'.disjoint_primeFactors)
  have h' : a'.Coprime c := (Nat.disjoint_primeFactors (by positivity) (by positivity)).mp
    (hs ▸ ha.disjoint_primeFactors)
  apply Nat.dvd_antisymm
  · exact h.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a c)
  · exact h'.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a' c')

private theorem count_unitary_keys (b : ℕ) (bpos : 0 < b) :
    (b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)).card ≤ 2 * 2 ^ b.primeFactors.card := by
  classical
  let k (g : ℕ) := Nat.gcd g (b / g)
  let a (g : ℕ) := g / k g
  let c (g : ℕ) := (b / g) / k g
  let D := b.divisors.filter (fun g => k g ∣ 2)
  let K := (Finset.Icc 1 2) ×ˢ b.primeFactors.powerset
  let code (g : ℕ) := (k g, (a g).primeFactors)
  have gd {g : ℕ} (hg : g ∈ D) : g ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
  have kg {g : ℕ} (hg : g ∈ D) : 0 < k g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (gd hg) bpos)
  have ag (g : ℕ) : a g * k g = g := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have cg (g : ℕ) : c g * k g = b / g := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have B {g : ℕ} (hg : g ∈ D) : (a g * c g) * (k g * k g) = b := calc
    _ = (a g * k g) * (c g * k g) := by ring
    _ = b := by rw [ag, cg, Nat.mul_div_cancel' (gd hg)]
  have count : D.card ≤ K.card := by
    apply Finset.card_le_card_of_injOn code
    · intro g hg
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨kg hg, ?_⟩, Finset.mem_powerset.mpr ?_⟩
      · exact Nat.le_of_dvd (by decide) (Finset.mem_filter.mp hg).2
      · exact Nat.primeFactors_mono ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)).trans (gd hg)) bpos.ne'
    · intro x hx y hy he
      have hk : k x = k y := congrArg Prod.fst he
      have hs : (a x).primeFactors = (a y).primeFactors := congrArg Prod.snd he
      have e : a x * c x = a y * c y := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (kg hx) (kg hx))
        rw [B hx, hk, B hy]
      have pp : 0 < a x * c x := Nat.pos_of_mul_pos_right (show 0 < (a x * c x) * (k x * k x) by rw [B hx]; exact bpos)
      have ax := coprime_factor_ext pp e (Nat.coprime_div_gcd_div_gcd (kg hx)) (Nat.coprime_div_gcd_div_gcd (kg hy)) hs
      rw [← ag x, ← ag y, ax, hk]
  simpa [K, Finset.card_product] using count

/-- Sharp unitary-key count when `¬ 4 ∣ b`: `gcd(g, b/g) ∣ 2` forces `gcd(g, b/g) = 1`, giving `≤ 2^ω(b)`. -/
private theorem count_unitary_keys_not_four_dvd {b : ℕ} (bpos : 0 < b) (h4 : ¬ 4 ∣ b) :
    (b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)).card ≤ 2 ^ b.primeFactors.card := by
  classical
  let D := b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)
  have hcop : ∀ g ∈ D, g.Coprime (b / g) := by
    intro g hg
    have hd : g ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
    have hk2 : Nat.gcd g (b / g) ∣ 2 := (Finset.mem_filter.mp hg).2
    have hkpos : 0 < Nat.gcd g (b / g) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hd bpos)
    have hkle : Nat.gcd g (b / g) ≤ 2 := Nat.le_of_dvd (by decide) hk2
    have hne2 : Nat.gcd g (b / g) ≠ 2 := by
      intro h2
      have h2g : 2 ∣ g := h2 ▸ Nat.gcd_dvd_left g (b / g)
      have h2bg : 2 ∣ b / g := h2 ▸ Nat.gcd_dvd_right g (b / g)
      have h4b : 4 ∣ g * (b / g) := Nat.mul_dvd_mul h2g h2bg
      rw [Nat.mul_div_cancel' hd] at h4b
      exact h4 h4b
    exact show Nat.gcd g (b / g) = 1 by omega
  have count : D.card ≤ b.primeFactors.powerset.card := by
    apply Finset.card_le_card_of_injOn Nat.primeFactors
    · intro g hg
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1 bpos.ne')
    · intro x hx y hy hs
      have hdx : x ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx).1).1
      have hdy : y ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hy).1).1
      have heq : x * (b / x) = y * (b / y) := by rw [Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy]
      have hpos : 0 < x * (b / x) := by rw [Nat.mul_div_cancel' hdx]; exact bpos
      exact coprime_factor_ext hpos heq (hcop x hx) (hcop y hy) hs
  simpa using count

private theorem root_factor {B D R X T U : ℤ}
    (hr : D*R^2=B*T+1) (hx : D*X^2=B*U+1) : B ∣ (X-R)*(X+R) := by
  refine ⟨R^2*U-X^2*T, ?_⟩
  linear_combination R^2*hx - X^2*hr

private theorem gcd_times_sum {B R X : ℤ} (hx : B ∣ (X-R)*(X+R)) :
    B ∣ (Int.gcd B (X-R) : ℤ)*(X+R) := by
  obtain ⟨q,hq⟩ := hx
  refine ⟨Int.gcdA B (X-R)*(X+R)+Int.gcdB B (X-R)*q, ?_⟩
  rw [Int.gcd_eq_gcd_ab]
  linear_combination Int.gcdB B (X-R)*hq

theorem roots_in_class {B D R X Y T U V : ℤ}
    (hr : D*R^2=B*T+1) (hx : D*X^2=B*U+1) (hy : D*Y^2=B*V+1)
    (hg : Int.gcd B (X-R) = Int.gcd B (Y-R)) : B ∣ 2*(Y-X) := by
  let g : ℤ := Int.gcd B (X-R)
  have h₁ : B ∣ g*(X+R) := gcd_times_sum (root_factor hr hx)
  have h₂ : B ∣ g*(Y+R) := by simpa only [g,hg] using gcd_times_sum (root_factor hr hy)
  have h₃ : B ∣ g*(Y-X) := by
    convert! dvd_sub h₂ h₁ using 1
    ring
  have gx : g ∣ X-R := Int.gcd_dvd_right ..
  have gy : g ∣ Y-R := by simpa only [g,hg] using Int.gcd_dvd_right B (Y-R)
  have gxy : g ∣ Y-X := by
    convert! dvd_sub gy gx using 1
    ring
  have plus : B ∣ (Y-X)*(X+R) := h₁.trans (mul_dvd_mul_right gxy _)
  have minus : B ∣ (Y-X)*(X-R) := by
    rw [mul_comm (Y-X) (X-R)]
    exact h₃.trans (mul_dvd_mul_right gx _)
  have twice : B ∣ 2*R*(Y-X) := by
    convert! dvd_sub plus minus using 1
    ring
  obtain ⟨k,hk⟩ := twice
  refine ⟨D*R*k-2*(Y-X)*T,?_⟩
  linear_combination D*R*hk-2*(Y-X)*hr

theorem root_key_valid {b : ℕ} (bpos : 0 < b) {D R X T U : ℤ}
    (hr : D*R^2=(b : ℤ)*T+1) (hx : D*X^2=(b : ℤ)*U+1) :
    let g := Int.gcd (b : ℤ) (X-R)
    Nat.gcd g (b/g) ∣ 2 := by
  let g := Int.gcd (b : ℤ) (X-R)
  let h := b/g
  let k := Nat.gcd g h
  change k ∣ 2
  have gb : g ∣ b := by exact_mod_cast Int.gcd_dvd_left (b : ℤ) (X-R)
  have gpos := Nat.pos_of_dvd_of_pos gb bpos
  have gh : (g : ℤ)*(h : ℤ)=(b : ℤ) := by exact_mod_cast Nat.mul_div_cancel' gb
  have gs : (b : ℤ) ∣ (g : ℤ)*(X+R) := gcd_times_sum (root_factor hr hx)
  obtain ⟨q,hq⟩ := gs
  have hs : (h : ℤ) ∣ X+R := by
    refine ⟨q,mul_left_cancel₀ (show (g : ℤ) ≠ 0 by exact_mod_cast gpos.ne') ?_⟩
    rw [← mul_assoc,gh,hq]
  have kg : (k : ℤ) ∣ (g : ℤ) := by exact_mod_cast Nat.gcd_dvd_left g h
  have kh : (k : ℤ) ∣ (h : ℤ) := by exact_mod_cast Nat.gcd_dvd_right g h
  have km : (k : ℤ) ∣ X-R := kg.trans (Int.gcd_dvd_right ..)
  have kp : (k : ℤ) ∣ X+R := kh.trans hs
  have kr := dvd_sub kp km
  rw [show X+R-(X-R)=2*R by ring] at kr
  have kb : (k : ℤ) ∣ (b : ℤ) := kg.trans (by exact_mod_cast gb)
  have old : (k : ℤ) ∣ (2*R)*(D*R)-2*((b : ℤ)*T) :=
    dvd_sub (dvd_mul_of_dvd_left kr _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left kb _) _)
  have two : (2 : ℤ) = (2*R)*(D*R)-2*((b : ℤ)*T) := by linear_combination -2*hr
  rw [← two] at old
  exact_mod_cast old


private def keySet (b : ℕ) : Finset ℕ :=
  b.divisors.filter (fun g => Nat.gcd g (b / g) ∣ 2)

private theorem mul_sq_mod (d p m : ℕ) :
    (d * p ^ 2) % m = ((d % m) * (p % m) ^ 2) % m := by
  rw [Nat.mul_mod d, Nat.pow_mod p]
  simp [Nat.mul_mod]

private theorem root_tag {d p q : ℕ}
    (hp : (d * p ^ 2) % 25 = 2) (hq : (d * q ^ 2) % 25 = 2)
    (ht : (p % 25 ≤ 12) ↔ (q % 25 ≤ 12)) : p ≡ q [MOD 25] := by
  have check : ∀ a x y : Fin 25, (a.val * x.val ^ 2) % 25 = 2 →
      (a.val * y.val ^ 2) % 25 = 2 → (x.val ≤ 12 ↔ y.val ≤ 12) → x.val = y.val := by
    decide +kernel
  exact check ⟨d % 25, Nat.mod_lt _ (by decide)⟩
    ⟨p % 25, Nat.mod_lt _ (by decide)⟩ ⟨q % 25, Nat.mod_lt _ (by decide)⟩
    ((mul_sq_mod d p 25).symm.trans hp) ((mul_sq_mod d q 25).symm.trans hq) ht

private theorem complementary_class {d p : ℕ} (h : (d * p ^ 2) % 25 = 2) :
    d % 5 = 2 ∨ d % 5 = 3 := by
  have test : ∀ a x : Fin 5, (a.val * x.val ^ 2) % 5 = 2 →
      a.val = 2 ∨ a.val = 3 := by decide
  exact test ⟨d % 5, Nat.mod_lt _ (by decide)⟩ ⟨p % 5, Nat.mod_lt _ (by decide)⟩
    ((mul_sq_mod d p 5).symm.trans (by omega))

private def tailWeight (cross : Bool) (lb d : ℕ) : ℕ :=
  if cross then 1 else min (31 / d) (Nat.sqrt ((4 * 1792580 + 4) / (lb * d))) + 1

/-- Each complementary divisor and root class contains only a short progression of roots. -/
private theorem tail_fibre {N b d lb : ℕ} {cross : Bool} (hb : 0 < b) (hN : N ≤ 1792580)
    (hl : 0 < lb) (hlb : lb ≤ b) (hd : 0 < d) (hcop : cross = true → Nat.Coprime b 25)
    (hd₂ : cross = true → 2 ≤ d) (S : Finset ℕ) (p : ℕ → ℕ)
    (hS : ∀ a ∈ S, a ≤ N ∧ N < 32 * p a ∧ d * (p a)^2 = b * a + 1)
    (hmod : cross = true → ∀ a ∈ S, (d * (p a)^2) % 25 = 2) :
    S.card ≤ (if cross then 2 else 1) * (keySet b).card * tailWeight cross lb d := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hn
    let T := if cross then (univ : Finset Bool) else {false}
    let M := (if cross then 25 else 1) * b
    let g (a : ℕ) := Int.gcd (b : ℤ) ((p a : ℤ) - (p a₀ : ℤ))
    let tag (a : ℕ) : Bool := cross && decide (p a % 25 ≤ 12)
    let pair (a : ℕ) := (g a, tag a)
    have hM : 0 < M := by dsimp [M]; split <;> positivity
    have eqz (a : ℕ) (ha : a ∈ S) :
        (d : ℤ) * (p a : ℤ)^2 = (b : ℤ) * (a : ℤ) + 1 := by exact_mod_cast (hS a ha).2.2
    have cover : S ⊆ ((keySet b).product T).biUnion (fun k => S.filter (fun a => pair a = k)) := by
      intro a ha
      have hgd : g a ∣ b := by
        exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (b : ℤ) ((p a : ℤ) - (p a₀ : ℤ)))
      have hgt : g a ∈ keySet b := mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hgd, hb.ne'⟩, root_key_valid hb (eqz a₀ ha₀) (eqz a ha)⟩
      have htag : tag a ∈ T := by
        cases cross
        · simp [tag, T]
        · exact mem_univ _
      exact mem_biUnion.mpr ⟨pair a, mem_product.mpr ⟨hgt, htag⟩, mem_filter.mpr ⟨ha, rfl⟩⟩
    have period (a c : ℕ) (ha : a ∈ S) (hc : c ∈ S) (he : pair a = pair c) :
        2 * p a ≡ 2 * p c [MOD M] := by
      have hbmod : 2 * p a ≡ 2 * p c [MOD b] := by
        have h := roots_in_class (eqz a₀ ha₀) (eqz a ha) (eqz c hc) (congrArg Prod.fst he)
        rw [Nat.modEq_iff_dvd]
        convert h using 1
        push_cast
        ring
      by_cases hx : cross = true
      · have ht : p a % 25 ≤ 12 ↔ p c % 25 ≤ 12 := by
          have ht := congrArg Prod.snd he
          simpa [pair, tag, hx] using ht
        have h25 := (root_tag (hmod hx a ha) (hmod hx c hc) ht).mul_left 2
        simpa [M, hx] using (Nat.modEq_and_modEq_iff_modEq_mul (hcop hx).symm).mp ⟨h25, hbmod⟩
      · simpa [M, show cross = false by cases cross <;> simp_all] using hbmod
    have per (k : ℕ × Bool) : (S.filter (fun a => pair a = k)).card ≤ tailWeight cross lb d := by
      let F := S.filter (fun a => pair a = k)
      by_cases hF : F.Nonempty
      · let p₀ := (F.image p).min' (hF.image p)
        obtain ⟨a₁, ha₁, hp₁⟩ := mem_image.mp (min'_mem (F.image p) (hF.image p))
        change p a₁ = p₀ at hp₁
        have h₁ := (mem_filter.mp ha₁).1
        let j (a : ℕ) := (2 * p a - 2 * p₀) / M
        have expand (a : ℕ) (ha : a ∈ F) : 2 * p a = 2 * p₀ + j a * M := by
          have hmin : p₀ ≤ p a := min'_le (F.image p) _ (mem_image_of_mem p ha)
          have hma := period a₁ a h₁ (mem_filter.mp ha).1
            ((mem_filter.mp ha₁).2.trans (mem_filter.mp ha).2.symm)
          rw [hp₁] at hma
          have hv := (Nat.modEq_iff_dvd' (show 2 * p₀ ≤ 2 * p a by omega)).mp hma
          have hcancel := Nat.div_mul_cancel hv
          change j a * M = 2 * p a - 2 * p₀ at hcancel
          omega
        suffices h : F.card ≤ (range (tailWeight cross lb d)).card by simpa using h
        apply card_le_card_of_injOn j
        · intro a ha
          apply mem_range.mpr
          have hea := expand a ha
          have ea := (hS a (mem_filter.mp ha).1).2.2
          have er := (hS a₁ h₁).2.2
          rw [hp₁] at er
          have hu := (hS a (mem_filter.mp ha).1).1
          have hlarge := (hS a₁ h₁).2.1
          rw [hp₁] at hlarge
          let m := if cross then 25 else 1
          have hM' : M = m * b := rfl
          have hm : 1 ≤ m := by dsimp [m]; split <;> decide
          have hjM : j a * M ≤ 2 * p a := by omega
          have hdiff : (2 * p a)^2 = (2 * p₀)^2 + (j a * M) * (2 * p a + 2 * p₀) := by
            nlinarith only [congrArg (fun x => x * (2 * p a + 2 * p₀)) hea]
          have hg : j a * d * m * p₀ ≤ N := by
            have hh := Nat.mul_le_mul_left (d * (j a * M))
              (show 4 * p₀ ≤ 2 * p a + 2 * p₀ by omega)
            rw [hM'] at hh hdiff
            have hm := Nat.mul_le_mul_left (4 * b) hu
            have h := congrArg (fun x => d * x) hdiff
            have hs : (j a * d * m * p₀) * (4 * b) ≤ N * (4 * b) := by
              nlinarith only [hh, hm, h, ea, er, Nat.zero_le (b * a₁)]
            exact Nat.le_of_mul_le_mul_right hs (by positivity)
          have hlt : j a * d * m < 32 := by
            by_contra! h
            have hh := Nat.mul_le_mul_right p₀ h
            omega
          by_cases hx : cross = true
          · have hm25 : m = 25 := by simp [m, hx]
            have := Nat.mul_le_mul_left (j a) (hd₂ hx)
            simp [tailWeight, hx]
            rw [hm25] at hlt
            omega
          · have hx' : cross = false := by cases cross <;> simp_all
            have hm1 : m = 1 := by simp [m, hx']
            rw [hm1, mul_one] at hlt
            have j₁ := (Nat.le_div_iff_mul_le hd).mpr (show j a * d ≤ 31 by omega)
            have j₂ : j a ≤ Nat.sqrt ((4 * 1792580 + 4) / (lb * d)) := by
              have hjb : j a * b ≤ 2 * p a := by simpa [hM', hm1] using hjM
              have hh := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hjb 2)
              have hh' : (j a)^2 * (lb * d) * b ≤ (4 * 1792580 + 4) * b := by
                have hm := Nat.mul_le_mul_left ((j a)^2 * d * b) hlb
                have hm' := Nat.mul_le_mul_left (4 * b) (hu.trans hN)
                have hb1 := Nat.succ_le_of_lt hb
                nlinarith only [hh, ea, hm, hm', hb1]
              have hp := Nat.le_of_mul_le_mul_right hh' hb
              exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (Nat.mul_pos hl hd)).mpr
                (by simpa [pow_two] using hp))
            simpa [tailWeight, hx', Nat.lt_succ_iff] using le_min j₁ j₂
        · intro a ha c hc he
          have ea := expand a ha
          have ec := expand c hc
          have hp : p a = p c := by rw [he] at ea; omega
          have ha' := (hS a (mem_filter.mp ha).1).2.2
          rw [hp, (hS c (mem_filter.mp hc).1).2.2] at ha'
          exact Nat.eq_of_mul_eq_mul_left hb (by omega)
      · have he := not_nonempty_iff_eq_empty.mp hF
        change F.card ≤ _
        rw [he, card_empty]
        exact Nat.zero_le _
    calc
      S.card ≤ _ := card_le_card cover
      _ ≤ ∑ k ∈ (keySet b).product T, (S.filter (fun a => pair a = k)).card := card_biUnion_le
      _ ≤ ∑ _k ∈ (keySet b).product T, tailWeight cross lb d := sum_le_sum (fun k _ => per k)
      _ = _ := by cases cross <;> simp [T, card_product, mul_comm]
  · simp [not_nonempty_iff_eq_empty.mp hn]

private def smallQ : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

/-- Bit `i` represents a nonzero quadratic residue `i`. -/
private def qrMask : ℕ → ℕ
  | 3 => 2
  | 5 => 18
  | 7 => 22
  | 11 => 570
  | 13 => 5658
  | 17 => 107286
  | 19 => 199410
  | 23 => 340830
  | 29 => 332473074
  | 31 => 303908790
  | _ => 0

private def qr (q d : ℕ) : Bool := (qrMask q).testBit (d % q)

private theorem qr_sound {q d p : ℕ} (hq : q ∈ smallQ) (h : (d * p ^ 2) % q = 1) : qr q d = true := by
  have check : ∀ q ∈ smallQ, ∀ a x : Fin q, (a.val * x.val ^ 2) % q = 1 →
      (qrMask q).testBit a.val = true := by decide +kernel
  have qp : 0 < q := by
    have test : ∀ q ∈ smallQ, 0 < q := by decide
    exact test q hq
  exact check q hq ⟨d % q, Nat.mod_lt _ qp⟩ ⟨p % q, Nat.mod_lt _ qp⟩
    ((mul_sq_mod d p q).symm.trans h)

private def twoPart (b : ℕ) : ℕ := Nat.gcd b 8

private theorem twoPart_values (b : ℕ) :
    twoPart b ∈ [1, 2, 4, 8] ∧ (2 ∣ b ↔ 2 ≤ twoPart b) ∧ (4 ∣ b ↔ 4 ≤ twoPart b) := by
  have h8 : twoPart b ∣ 8 := Nat.gcd_dvd_right _ _
  have low : 0 < twoPart b := Nat.pos_of_dvd_of_pos h8 (by decide)
  have hi : twoPart b ≤ 8 := Nat.le_of_dvd (by decide) h8
  have d2 : 2 ∣ b ↔ 2 ∣ twoPart b :=
    ⟨fun h => Nat.dvd_gcd h (by decide), fun h => h.trans (Nat.gcd_dvd_left _ _)⟩
  have d4 : 4 ∣ b ↔ 4 ∣ twoPart b :=
    ⟨fun h => Nat.dvd_gcd h (by decide), fun h => h.trans (Nat.gcd_dvd_left _ _)⟩
  rw [d2, d4]
  interval_cases (twoPart b) <;> first | decide | exact False.elim ((by decide : ¬ _ ∣ 8) h8)

private def support (b : ℕ) : List ℕ := smallQ.filter (fun q => decide (q ∣ b))

private def omitted (b : ℕ) : Finset ℕ := (b.primeFactors.erase 2) \ (support b).toFinset

private theorem support_nodup (b : ℕ) : (support b).Nodup :=
  (show smallQ.Nodup by decide).filter _

private theorem support_sub (b : ℕ) (hb : b ≠ 0) : (support b).toFinset ⊆ b.primeFactors.erase 2 := by
  intro q hq
  obtain ⟨hq, hqb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
  have test : ∀ q ∈ smallQ, q.Prime ∧ q ≠ 2 := by decide
  exact mem_erase.mpr ⟨(test q hq).2, Nat.mem_primeFactors.mpr ⟨(test q hq).1, of_decide_eq_true hqb, hb⟩⟩

private def tailLb (m : ℕ) (s : List ℕ) (t : ℕ) : ℕ := m * s.prod * 37^t

private theorem tail_support {b : ℕ} (hb : 0 < b) (hbmax : b ≤ 1792580) :
    tailLb (twoPart b) (support b) (omitted b).card ≤ b ∧ (omitted b).card < 4 := by
  let O := b.primeFactors.erase 2
  let s := (support b).toFinset
  let t := omitted b
  have hs : s ⊆ O := support_sub b hb.ne'
  have large (q : ℕ) (hq : q ∈ t) : 37 ≤ q := by
    obtain ⟨hqO, hqs⟩ := mem_sdiff.mp hq
    have hqP := Nat.mem_primeFactors.mp (mem_of_mem_erase hqO)
    have htest : ∀ q : Fin 37, q.val.Prime → q.val = 2 ∨ q.val ∈ smallQ := by decide
    by_contra! h
    rcases htest ⟨q, h⟩ hqP.1 with h2 | hqsmall
    · exact (ne_of_mem_erase hqO) h2
    · exact hqs (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hqsmall, decide_eq_true hqP.2.1⟩))
  have ht_prod : 37^t.card ≤ ∏ q ∈ t, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' large
  have m_dvd : twoPart b ∣ b := Nat.gcd_dvd_left _ _
  have cop : Nat.Coprime (twoPart b) (∏ q ∈ O, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have h8 := h.trans (Nat.gcd_dvd_right b 8)
    have hd : q ∣ 2 := hp.dvd_of_dvd_pow (n := 3) h8
    exact (ne_of_mem_erase hq) ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have hdvd : (∏ q ∈ O, q) ∣ b :=
    (Finset.prod_dvd_prod_of_subset _ _ id (erase_subset ..)).trans (Nat.prod_primeFactors_dvd b)
  have hpos : 0 < twoPart b := Nat.pos_of_dvd_of_pos m_dvd hb
  have split : (∏ q ∈ s, q) * (∏ q ∈ t, q) = ∏ q ∈ O, q := by
    change (∏ q ∈ s, q) * (∏ q ∈ O \ s, q) = _
    rw [← Finset.prod_union disjoint_sdiff, union_sdiff_of_subset hs]
  have hmain : tailLb (twoPart b) (support b) t.card ≤ b := by
    unfold tailLb
    rw [show (support b).prod = ∏ q ∈ s, q by
      simpa using (List.prod_toFinset id (support_nodup b)).symm]
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht_prod)).trans ?_
    rw [split]
    exact Nat.le_of_dvd hb (cop.mul_dvd_of_dvd_of_dvd m_dvd hdvd)
  refine ⟨hmain, ?_⟩
  by_contra! hn
  have hl : 0 < (support b).prod := List.prod_pos (fun q hq => by
    have h := (List.mem_filter.mp hq).1
    have test : ∀ q ∈ smallQ, 0 < q := by decide
    exact test q h)
  have hm := Nat.mul_pos hpos hl
  have hk := Nat.pow_le_pow_right (by decide : 0 < 37) hn
  have hh := Nat.mul_le_mul (Nat.succ_le_of_lt hm) hk
  change twoPart b * (support b).prod * 37^(omitted b).card ≤ b at hmain
  norm_num at hh
  omega

private def keyFactor (m : ℕ) : ℕ :=
  (if 4 ≤ m then 2 else 1) * (if 2 ≤ m then 2 else 1)

private theorem keys_support {b : ℕ} (hb : 0 < b) :
    (keySet b).card ≤ keyFactor (twoPart b) * 2^((support b).length + (omitted b).card) := by
  have hsub := support_sub b hb.ne'
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [List.toFinset_card_of_nodup (support_nodup b)] at hc
  have h2 : 2 ∈ b.primeFactors ↔ 2 ≤ twoPart b := by
    rw [← (twoPart_values b).2.1, Nat.mem_primeFactors]
    simp [Nat.prime_two, hb.ne']
  have he : b.primeFactors.card =
      (support b).length + (omitted b).card + (if 2 ≤ twoPart b then 1 else 0) := by
    change (omitted b).card + (support b).length = (b.primeFactors.erase 2).card at hc
    by_cases h : 2 ≤ twoPart b
    · have h' := card_erase_add_one (h2.mpr h)
      simp [h]
      omega
    · rw [erase_eq_of_notMem (fun hz => h (h2.mp hz))] at hc
      simp [h]
      omega
  by_cases h : 4 ≤ twoPart b
  · have hbnd := count_unitary_keys b hb
    change (keySet b).card ≤ _ at hbnd
    simpa only [he, keyFactor, if_pos h, if_pos (show 2 ≤ twoPart b by omega), pow_succ,
      mul_comm, mul_left_comm, mul_assoc] using hbnd
  · have hbnd := count_unitary_keys_not_four_dvd hb (fun h4 => h ((twoPart_values b).2.2.mp h4))
    change (keySet b).card ≤ _ at hbnd
    by_cases h₂ : 2 ≤ twoPart b <;>
      simpa [he, keyFactor, h, h₂, pow_succ, mul_comm] using hbnd

private def saving (q : ℕ) : ℕ := if q = 5 then 0 else (2 * 986747) / (25 * q ^ 2)

private def tailAllowance (cross : Bool) (b : ℕ) (s : List ℕ) : ℕ :=
  if cross then 145*b/10000 + 64 else 8*b/1000 + 1050 + (s.map saving).sum

private def tailAllowed (cross : Bool) (m : ℕ) (s : List ℕ) (d : ℕ) : Bool :=
  (!cross || decide (d % 5 = 2 ∨ d % 5 = 3)) &&
    (d % m == 1 % m) && s.all (fun q => qr q d)

private def tailMult (cross : Bool) (m : ℕ) (s : List ℕ) (t : ℕ) : ℕ :=
  (if cross then 2 else 1) * (keyFactor m * 2^(s.length+t))

private def checkPrefix (cross : Bool) (lb mult : ℕ) (s : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, accum =>
      let next := accum + tailWeight cross lb d
      decide (mult * next ≤ tailAllowance cross (max lb (986747*d/1024)) s) &&
        checkPrefix cross lb mult s ds next

private def tailCandidates (cross : Bool) (m : ℕ) (s : List ℕ) : List ℕ :=
  ((List.range' 1 1024).filter (tailAllowed cross m s))

private def tailWeightFast (cross : Bool) (lb d : ℕ) : ℕ :=
  if cross then 1
  else if 31 < d then 1
  else min (31 / d) (Nat.sqrt ((4 * 1792580 + 4) / (lb * d))) + 1

private theorem tailWeightFast_eq (cross : Bool) (lb d : ℕ) :
    tailWeightFast cross lb d = tailWeight cross lb d := by
  cases cross
  · dsimp [tailWeightFast, tailWeight]
    split
    · next h => simp [Nat.div_eq_of_lt h]
    · rfl
  · rfl

private def tailAllowanceFast (cross : Bool) (b sav : ℕ) : ℕ :=
  if cross then 145 * b / 10000 + 64 else 8 * b / 1000 + 1050 + sav

private def checkPrefixFast (cross : Bool) (lb mult sav : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, accum =>
      let next := accum + tailWeightFast cross lb d
      decide (mult * next ≤ tailAllowanceFast cross (max lb (986747 * d / 1024)) sav) &&
        checkPrefixFast cross lb mult sav ds next

private theorem checkPrefixFast_eq (cross : Bool) (lb mult : ℕ) (s : List ℕ) (ds : List ℕ) (a : ℕ) :
    checkPrefixFast cross lb mult (s.map saving).sum ds a = checkPrefix cross lb mult s ds a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    simp only [checkPrefixFast, checkPrefix, tailWeightFast_eq, tailAllowanceFast, tailAllowance, ih]
    rfl

private theorem prefix_sound {cross : Bool} {lb mult b cap : ℕ} {s : List ℕ}
    (hlo : lb ≤ b) (hcap : 986747 * cap / 1024 ≤ b) (ds : List ℕ)
    (hs : ds.Pairwise (· ≤ ·)) (a : ℕ) (ha : mult*a ≤ tailAllowance cross b s)
    (hc : checkPrefix cross lb mult s ds a = true) :
    mult * (a + ((ds.filter (fun d => decide (d ≤ cap))).map (tailWeight cross lb)).sum)
      ≤ tailAllowance cross b s := by
  induction ds generalizing a with
  | nil => simpa using ha
  | cons d ds ih =>
    simp only [checkPrefix, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : d ≤ cap
    · have hlo' : max lb (986747 * d / 1024) ≤ b :=
        max_le hlo ((Nat.div_le_div_right (Nat.mul_le_mul_left 986747 h)).trans hcap)
      have next := hc.1.trans (show tailAllowance cross (max lb (986747*d/1024)) s ≤
          tailAllowance cross b s by cases cross <;> simp [tailAllowance] <;> omega)
      simpa [h, Nat.add_assoc] using ih (List.pairwise_cons.mp hs).2 _ next hc.2
    · have no : ∀ x ∈ ds, ¬ (decide (x ≤ cap) : Bool) = true := by
        intro x hx
        have := (List.pairwise_cons.mp hs).1 x hx
        simp; omega
      simpa [h, List.filter_eq_nil_iff.mpr no] using ha

private def checkLeaf (cross : Bool) (m prod slen sav : ℕ) (ds : List ℕ) : Bool :=
  (List.range 4).all fun t =>
    let lb := prod * 37 ^ t
    if 1792580 < lb then true
    else checkPrefixFast cross lb ((if cross then 2 else 1) * (keyFactor m * 2 ^ (slen + t))) sav ds 0

private def checkDFS (cross : Bool) (m : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | [], prod, slen, sav, ds => checkLeaf cross m prod slen sav ds
  | q :: qs, prod, slen, sav, ds =>
      checkDFS cross m qs prod slen sav ds &&
      if cross && q == 5 then true
      else
        let prod' := prod * q
        if 1792580 < prod' then true
        else checkDFS cross m qs prod' (slen + 1) (sav + saving q) (ds.filter (qr q))

private def baseCandidates (cross : Bool) (m : ℕ) : List ℕ :=
  (List.range' 1 1024).filter
    (fun d => (!cross || decide (d % 5 = 2 ∨ d % 5 = 3)) && (d % m == 1 % m))

private theorem checkDFS_sound {cross : Bool} {m : ℕ} (P : ℕ → Bool) :
    ∀ (qs : List ℕ) (prod slen sav : ℕ) (ds : List ℕ),
      (∀ q ∈ qs, 0 < q) →
      checkDFS cross m qs prod slen sav ds = true →
      (cross = true → 5 ∉ qs.filter P) →
      prod * (qs.filter P).prod ≤ 1792580 →
      checkLeaf cross m (prod * (qs.filter P).prod) (slen + (qs.filter P).length)
        (sav + ((qs.filter P).map saving).sum)
        (ds.filter (fun d => (qs.filter P).all (fun q => qr q d))) = true
  | [], prod, slen, sav, ds, _, hc, _, _ => by
      simpa [checkDFS] using hc
  | q :: qs, prod, slen, sav, ds, hpos, hc, h5, hprod => by
      simp only [checkDFS, Bool.and_eq_true] at hc
      have hpos' : ∀ r ∈ qs, 0 < r := fun r hr => hpos r (List.mem_cons_of_mem q hr)
      cases hPq : P q
      · simp only [List.filter_cons, hPq, Bool.false_eq_true, ↓reduceIte] at h5 hprod ⊢
        exact checkDFS_sound P qs prod slen sav ds hpos' hc.1 h5 hprod
      · simp only [List.filter_cons, hPq, ↓reduceIte] at h5 hprod ⊢
        have hc5 : ¬ (cross = true ∧ (q == 5) = true) := by
          rintro ⟨rfl, hq5⟩
          exact h5 rfl ((beq_iff_eq.mp hq5) ▸ List.mem_cons_self)
        have hpos_r : 0 < (qs.filter P).prod :=
          List.prod_pos (fun r hr => hpos' r (List.mem_filter.mp hr).1)
        have hprod1 : prod * q ≤ 1792580 := by
          rw [List.prod_cons, ← Nat.mul_assoc] at hprod
          exact (Nat.le_mul_of_pos_right _ hpos_r).trans hprod
        have hc2 : checkDFS cross m qs (prod * q) (slen + 1) (sav + saving q) (ds.filter (qr q)) = true := by
          have h := hc.2
          rw [if_neg hc5, if_neg (not_lt.mpr hprod1)] at h
          exact h
        have h5' : cross = true → 5 ∉ qs.filter P := fun hx hmem =>
          h5 hx (List.mem_cons_of_mem q hmem)
        have hprod' : (prod * q) * (qs.filter P).prod ≤ 1792580 := by
          simpa [List.prod_cons, Nat.mul_assoc] using hprod
        have ih := checkDFS_sound P qs (prod * q) (slen + 1) (sav + saving q)
          (ds.filter (qr q)) hpos' hc2 h5' hprod'
        have hfilt : (ds.filter (qr q)).filter (fun d => (qs.filter P).all (fun r => qr r d)) =
            ds.filter (fun d => (q :: qs.filter P).all (fun r => qr r d)) := by
          rw [List.filter_filter]
          congr 1
          ext d
          simp [Bool.and_comm]
        rw [hfilt] at ih
        simpa [List.prod_cons, List.length_cons, List.map_cons, List.sum_cons,
          Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem cofactor_cert_t1 :
    checkDFS true 1 smallQ 1 0 0 (baseCandidates true 1) = true := by decide +kernel
private theorem cofactor_cert_t2 :
    checkDFS true 2 smallQ 2 0 0 (baseCandidates true 2) = true := by decide +kernel
private theorem cofactor_cert_t4 :
    checkDFS true 4 smallQ 4 0 0 (baseCandidates true 4) = true := by decide +kernel
private theorem cofactor_cert_t8 :
    checkDFS true 8 smallQ 8 0 0 (baseCandidates true 8) = true := by decide +kernel
private theorem cofactor_cert_f2 :
    checkDFS false 2 smallQ 2 0 0 (baseCandidates false 2) = true := by decide +kernel
private theorem cofactor_cert_f4 :
    checkDFS false 4 smallQ 4 0 0 (baseCandidates false 4) = true := by decide +kernel
private theorem cofactor_cert_f8 :
    checkDFS false 8 smallQ 8 0 0 (baseCandidates false 8) = true := by decide +kernel

/-- The crossed residue classes and the even witness case use the same cofactor
prefix test, with different bounds on the number of roots in each divisor class. -/
private theorem cofactor_certificate (cross : Bool) (m : ℕ)
    (hm : m ∈ [2, 4, 8] ∨ (cross = true ∧ m = 1)) :
    checkDFS cross m smallQ m 0 0 (baseCandidates cross m) = true := by
  rcases hm with hm | ⟨rfl, rfl⟩
  · cases cross <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl | rfl
    · exact cofactor_cert_f2
    · exact cofactor_cert_f4
    · exact cofactor_cert_f8
    · exact cofactor_cert_t2
    · exact cofactor_cert_t4
    · exact cofactor_cert_t8
  · exact cofactor_cert_t1

private theorem tail_table {b N : ℕ} {cross : Bool} (hN : 986747 ≤ N)
    (hb : 0 < b) (hbN : b ≤ N) (hN' : N ≤ 1792580)
    (h5 : cross = true → ¬ 5 ∣ b) (he : cross = false → 2 ∣ b) :
    let m := twoPart b
    let s := support b
    let t := (omitted b).card
    let lb := tailLb m s t
    let ds := (tailCandidates cross m s).filter (fun d => decide (d ≤ 1024*b/N))
    tailMult cross m s t * (ds.map (tailWeight cross lb)).sum ≤ tailAllowance cross b s := by
  dsimp only
  let m := twoPart b
  let s := support b
  let t := (omitted b).card
  let lb := tailLb m s t
  let ds := tailCandidates cross m s
  have hm := twoPart_values b
  have ht := tail_support hb (hbN.trans hN')
  have hcert : checkDFS cross m smallQ m 0 0 (baseCandidates cross m) = true :=
    cofactor_certificate cross m (by
      rcases (show m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 by simpa using hm.1) with hi | hi | hi | hi
      · have hcross : cross = true := by
          cases cross
          · have hv := hm.2.1.mp (he rfl)
            omega
          · rfl
        exact Or.inr ⟨hcross, hi⟩
      · exact Or.inl (by simp [hi])
      · exact Or.inl (by simp [hi])
      · exact Or.inl (by simp [hi]))
  have hposQ : ∀ q ∈ smallQ, 0 < q := by decide
  have h5s : cross = true → 5 ∉ s := fun hx hmem =>
    h5 hx (of_decide_eq_true (List.mem_filter.mp hmem).2)
  have hprod : m * s.prod ≤ 1792580 := by
    have hpow : 0 < 37 ^ t := by positivity
    have h1 : m * s.prod ≤ m * s.prod * 37 ^ t := Nat.le_mul_of_pos_right _ hpow
    exact h1.trans (ht.1.trans (hbN.trans hN'))
  have hleaf := checkDFS_sound (fun q => decide (q ∣ b)) smallQ m 0 0 (baseCandidates cross m)
    hposQ hcert h5s hprod
  have hds : (baseCandidates cross m).filter (fun d => s.all (fun q => qr q d)) = ds := by
    simp only [baseCandidates, ds, tailCandidates, List.filter_filter]
    congr 1
    ext d
    simp only [tailAllowed, Bool.and_comm]
  change checkLeaf cross m (m * s.prod) (0 + s.length) (0 + (s.map saving).sum)
    ((baseCandidates cross m).filter (fun d => s.all (fun q => qr q d))) = true at hleaf
  rw [Nat.zero_add, Nat.zero_add, hds] at hleaf
  have entry := List.all_eq_true.mp hleaf t (List.mem_range.mpr ht.2)
  change (if 1792580 < lb then true else
    checkPrefixFast cross lb (tailMult cross m s t) (s.map saving).sum ds 0) = true at entry
  rw [if_neg (not_lt.mpr (ht.1.trans (hbN.trans hN'))), checkPrefixFast_eq] at entry
  have hs : ds.Pairwise (· ≤ ·) :=
    ((List.pairwise_lt_range' (s := 1) (step := 1) (by decide : 0 < 1)).imp
      (fun h => h.le)).filter _
  have f : 986747 * (1024*b/N) / 1024 ≤ b := by
    apply Nat.div_le_of_le_mul
    exact (Nat.mul_le_mul_right (1024*b/N) hN).trans (by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self (1024*b) N)
  simpa only [Nat.zero_add] using
    prefix_sound ht.1 f ds hs 0 (by simp) entry

private theorem tail_divisor {N b a p : ℕ} (hN : 986747 ≤ N) (ha : a ≤ N)
    (hp : N < 32 * p) (h : p * p ∣ a * b + 1) :
    let d := (a * b + 1) / p^2
    0 < d ∧ d ≤ 1024*b/N ∧ d * p^2 = b*a + 1 := by
  dsimp only
  set d := (a * b + 1) / p^2
  have eq : d * p^2 = b * a + 1 := by
    simpa [d, pow_two, Nat.mul_comm a b] using Nat.div_mul_cancel h
  have hd : 0 < d := by
    by_contra! hz
    rw [Nat.le_zero.mp hz, zero_mul] at eq
    omega
  have hz : d * N ≤ 1024*b := by
    by_contra! h
    have hi := Nat.mul_le_mul_right N (show 1024*b + 1 ≤ d*N by omega)
    have hlt := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hp (by decide : 2 ≠ 0)) hd
    have hle := Nat.mul_le_mul_left (1024*b) ha
    nlinarith only [hi, hlt, hle, eq, hN]
  exact ⟨hd, (Nat.le_div_iff_mul_le (by omega)).2 hz, eq⟩

private theorem mod_of_dvd_seven {a b d p : ℕ} {m : ℕ} (hm : m ∣ b) (h8 : m ∣ 8)
    (hp : p % 2 = 1) (h : d * p^2 = b*a+1) : d % m = 1 % m := by
  have hp8 : p^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have hlt := Nat.mod_lt p (by decide : 0 < 8)
    have hm : p % 8 % 2 = 1 := by omega
    interval_cases (p % 8) <;> simp_all
  have hpp : p ^ 2 ≡ 1 [MOD m] := (show p ^ 2 ≡ 1 [MOD 8] from hp8).of_dvd h8
  have hb : b * a + 1 ≡ 1 [MOD m] := by
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm a)).add_right 1
  rw [← h] at hb
  change d ≡ 1 [MOD m]
  simpa only [mul_one] using (hpp.mul_left d).symm.trans hb

private theorem large_off {N b : ℕ} {cross : Bool} (hN : 986747 ≤ N) (hN' : N ≤ 1792580)
    (hb : 0 < b) (hbN : b ≤ N) (h5 : cross = true → ¬ 5 ∣ b) (h2 : cross = false → 2 ∣ b)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≤ N ∧ ∃ p, p.Prime ∧ N < 32*p ∧ p*p ∣ a*b+1)
    (hmod : cross = true → ∀ a ∈ S, (a*b+1) % 25 = 2) :
    S.card ≤ tailAllowance cross b (support b) := by
  classical
  let p (a : ℕ) := if ha : a ∈ S then (hS a ha).2.choose else 0
  have hp (a : ℕ) (ha : a ∈ S) : (p a).Prime ∧ N < 32*p a ∧ p a * p a ∣ a*b+1 := by
    simpa only [p, dif_pos ha] using (hS a ha).2.choose_spec
  let d (a : ℕ) := (a*b+1) / (p a)^2
  let m := twoPart b
  let s := support b
  let t := (omitted b).card
  let lb := tailLb m s t
  let ds := (tailCandidates cross m s).filter (fun u => decide (u ≤ 1024*b/N))
  have hd (a : ℕ) (ha : a ∈ S) : 0 < d a ∧ d a ≤ 1024*b/N ∧ d a * (p a)^2 = b*a+1 :=
    tail_divisor hN (hS a ha).1 (hp a ha).2.1 (hp a ha).2.2
  have hdmod (a : ℕ) (ha : a ∈ S) (hx : cross = true) :
      (d a * (p a)^2) % 25 = 2 := by rw [(hd a ha).2.2, Nat.mul_comm b a, hmod hx a ha]
  have allowed (a : ℕ) (ha : a ∈ S) : d a ∈ ds := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨?_, ?_⟩, decide_eq_true (hd a ha).2.1⟩
    · apply List.mem_range'.mpr
      refine ⟨d a - 1, ?_, by have := (hd a ha).1; omega⟩
      have hp := (hd a ha).1
      have h1 := (hd a ha).2.1
      have h2 := Nat.div_le_div_right (c := N) (Nat.mul_le_mul_left 1024 hbN)
      have h3 : 1024 * N / N = 1024 := Nat.mul_div_cancel _ (by omega)
      omega
    · simp only [tailAllowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · cases cross
        · exact Or.inl rfl
        · exact Or.inr (complementary_class (hdmod a ha rfl))
      · apply mod_of_dvd_seven (Nat.gcd_dvd_left b 8) (Nat.gcd_dvd_right b 8)
        · exact Nat.odd_iff.mp ((hp a ha).1.odd_of_ne_two (by have := (hp a ha).2.1; omega))
        · exact (hd a ha).2.2
      · apply List.all_eq_true.mpr
        intro q hq
        have hq' := List.mem_filter.mp hq
        have hpos : 1 < q := by
          have test : ∀ q ∈ smallQ, 1 < q := by decide
          exact test q hq'.1
        apply qr_sound hq'.1
        rw [(hd a ha).2.2]
        have hm : b * a + 1 ≡ 1 [MOD q] :=
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (of_decide_eq_true hq'.2) a)).add_right 1
        exact (show (b*a+1) % q = 1 % q from hm).trans (Nat.mod_eq_of_lt hpos)
  have cover : S ⊆ ds.toFinset.biUnion (fun u => S.filter (fun a => d a = u)) :=
    fun a ha => mem_biUnion.mpr ⟨d a, List.mem_toFinset.mpr (allowed a ha), mem_filter.mpr ⟨ha,rfl⟩⟩
  have hlo : 0 < lb := by
    have hm : 0 < m := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right b 8) (by decide)
    have hs' : 0 < s.prod := List.prod_pos (fun q hq => by
      have test : ∀ q ∈ smallQ, 0 < q := by decide
      exact test q (List.mem_filter.mp hq).1)
    exact Nat.mul_pos (Nat.mul_pos hm hs') (by positivity)
  have hc : cross = true → b.Coprime 25 := fun hx =>
    (show b.Coprime (5^2) from ((Nat.prime_five.coprime_iff_not_dvd.mpr (h5 hx)).symm).pow_right 2)
  have fibre (u : ℕ) (hu : u ∈ ds.toFinset) :
      (S.filter (fun a => d a = u)).card ≤ tailMult cross m s t * tailWeight cross lb u := by
    have hup : 0 < u := by
      obtain ⟨j, hj, hj'⟩ := List.mem_range'.mp (List.mem_filter.mp (List.mem_filter.mp
        (List.mem_toFinset.mp hu)).1).1
      omega
    have hu₂ : cross = true → 2 ≤ u := by
      intro hx
      have hh := (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hu)).1).2
      simp only [tailAllowed, hx, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hh
      omega
    refine (tail_fibre hb hN' hlo (tail_support hb (hbN.trans hN')).1 hup hc hu₂ _ p ?_ ?_).trans ?_
    · intro a ha
      obtain ⟨haS, hea⟩ := mem_filter.mp ha
      exact ⟨(hS a haS).1, (hp a haS).2.1, hea ▸ (hd a haS).2.2⟩
    · intro hx a ha
      obtain ⟨haS, hea⟩ := mem_filter.mp ha
      exact hea ▸ hdmod a haS hx
    · apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_left _ (keys_support hb)
  have hnd : ds.Nodup := ((List.nodup_range' ..).filter _).filter _
  calc
    S.card ≤ _ := card_le_card cover
    _ ≤ ∑ u ∈ ds.toFinset, (S.filter (fun a => d a = u)).card := card_biUnion_le
    _ ≤ ∑ u ∈ ds.toFinset, tailMult cross m s t * tailWeight cross lb u := sum_le_sum fibre
    _ = tailMult cross m s t * (ds.map (tailWeight cross lb)).sum := by
      rw [← Finset.mul_sum, List.sum_toFinset _ hnd]
    _ ≤ _ := tail_table hN hb hbN hN' h5 h2

private def trialPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]
private def trialProduct : ℕ := 256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112487730
private def sieveRows : Array (ℕ × ℕ × ℕ × ℕ × ℕ) := #[
  (97, 45, 50870941, 1553255, 1487601), (75, 38, 142347, 142347, 144739), (70, 33, 44796, 44796, 43479),
  (67, 33, 21536, 21536, 21275), (66, 34, 12643, 12643, 13105), (64, 33, 8182, 8182, 8424),
  (63, 30, 5695, 5695, 5427), (62, 30, 4250, 4250, 4112), (59, 30, 3157, 3157, 3208),
  (62, 29, 2648, 2648, 2472), (54, 26, 1894, 1894, 1819), (62, 31, 1830, 1830, 1819),
  (56, 30, 1403, 1403, 1483), (59, 27, 1273, 1273, 1156), (57, 32, 1064, 1064, 1175),
  (55, 28, 901, 901, 907), (56, 31, 813, 813, 883), (58, 27, 752, 752, 686),
  (57, 29, 665, 665, 664), (55, 24, 580, 580, 495), (56, 26, 538, 538, 487),
  (52, 26, 461, 461, 442), (47, 22, 376, 376, 340), (60, 30, 443, 443, 430),
  (57, 31, 399, 399, 409), (54, 26, 334, 334, 319), (53, 28, 318, 318, 318),
  (48, 24, 270, 270, 254), (58, 28, 290, 290, 280), (55, 27, 275, 275, 245),
  (54, 25, 267, 267, 224), (52, 28, 208, 208, 224), (48, 21, 192, 192, 168),
  (54, 26, 216, 216, 183), (51, 23, 204, 204, 161), (57, 33, 211, 211, 221),
  (44, 23, 132, 132, 138), (51, 27, 153, 153, 162), (52, 28, 156, 156, 168),
  (55, 29, 165, 165, 148), (48, 21, 144, 144, 105), (53, 23, 159, 159, 115),
  (53, 29, 159, 159, 145), (51, 24, 138, 138, 110), (54, 27, 108, 108, 108),
  (47, 23, 94, 94, 92), (58, 33, 116, 116, 132), (49, 24, 98, 98, 96),
  (44, 22, 88, 88, 88), (49, 25, 98, 98, 100), (52, 26, 104, 104, 90),
  (48, 28, 96, 96, 84), (57, 28, 114, 114, 84), (41, 19, 82, 82, 57),
  (54, 25, 108, 108, 75), (54, 26, 108, 108, 78), (48, 24, 96, 96, 72),
  (49, 21, 98, 98, 63), (46, 24, 92, 92, 72), (47, 25, 94, 94, 75),
  (51, 25, 102, 102, 75), (49, 24, 85, 85, 67), (45, 21, 45, 45, 42),
  (53, 28, 53, 53, 56), (50, 22, 50, 50, 44), (57, 32, 57, 57, 64),
  (47, 23, 47, 47, 46), (50, 22, 50, 50, 44), (48, 22, 48, 48, 44),
  (44, 23, 44, 44, 46), (49, 24, 49, 49, 48), (51, 27, 51, 51, 54),
  (50, 27, 50, 50, 54), (48, 22, 48, 48, 44), (46, 24, 46, 46, 48),
  (46, 22, 46, 46, 44), (52, 27, 52, 52, 54), (47, 19, 47, 47, 38),
  (43, 23, 43, 43, 46), (48, 18, 48, 48, 36), (49, 28, 49, 49, 56),
  (54, 26, 54, 54, 52), (55, 26, 55, 55, 52), (49, 27, 49, 49, 54),
  (40, 18, 40, 40, 36), (48, 29, 48, 48, 58), (48, 24, 48, 48, 48),
  (47, 21, 47, 47, 28), (45, 26, 45, 45, 26), (44, 23, 44, 44, 23),
  (48, 21, 48, 48, 21), (43, 21, 43, 43, 21), (50, 25, 50, 50, 25),
  (48, 27, 48, 48, 27), (46, 21, 46, 46, 21), (49, 26, 49, 49, 26),
  (49, 24, 49, 49, 24), (52, 22, 52, 52, 22), (44, 17, 44, 44, 17),
  (43, 26, 43, 43, 26), (52, 23, 52, 52, 23), (48, 27, 48, 48, 27),
  (45, 25, 45, 45, 25), (48, 28, 48, 48, 28), (45, 23, 45, 45, 23),
  (43, 21, 43, 43, 21), (53, 26, 53, 53, 26), (43, 23, 43, 43, 23),
  (46, 23, 46, 46, 23), (49, 25, 49, 49, 25)
]

private def candidate (p : ℕ) : Bool :=
  if p ≤ 241 then decide p.Prime else decide (p.gcd trialProduct = 1)

private theorem candidate_of_prime {p : ℕ} (hp : p.Prime) : candidate p = true := by
  by_cases h : p ≤ 241
  · simp [candidate, h, hp]
  · suffices hn : ¬ p ∣ trialProduct by
      simp [candidate, h, show p.gcd trialProduct = 1 from hp.coprime_iff_not_dvd.mpr hn]
    rw [show trialProduct = trialPrimes.prod by decide]
    intro hprod
    have exists_factor (l : List ℕ) (h : p ∣ l.prod) : ∃ q ∈ l, p ∣ q := by
      induction l with
      | nil => exact (hp.not_dvd_one h).elim
      | cons q qs ih =>
        rcases hp.dvd_mul.mp (show p ∣ q*qs.prod from h) with hq | hs
        · exact ⟨q, List.mem_cons_self, hq⟩
        · obtain ⟨r, hr, h⟩ := ih hs
          exact ⟨r, List.mem_cons_of_mem _ hr, h⟩
    obtain ⟨q, hq, hd⟩ := exists_factor _ hprod
    have test : ∀ q ∈ trialPrimes, 0 < q ∧ q ≤ 241 := by decide
    exact h ((Nat.le_of_dvd (test q hq).1 hd).trans (test q hq).2)

private def scale : ℕ := 1000000000

private def weight (k q : ℕ) : ℕ := (k*scale+q*q-1)/(q*q)

private theorem weight_ge {k q : ℕ} (hk : 0 < k) (hq : 0 < q) :
    k*scale ≤ weight k q * (q*q) := by
  unfold weight
  have hh := Nat.mod_add_div (k*scale+q*q-1) (q*q)
  have := Nat.mod_lt (k*scale+q*q-1) (Nat.mul_pos hq hq)
  have hpos : 0 < k*scale := Nat.mul_pos hk (by decide)
  rw [Nat.mul_comm (q*q)] at hh
  omega

private def primeBlock (i : ℕ) : List ℕ := (List.range' (512*i) 512).filter candidate

private def wI (p : ℕ) : ℕ := if 5 < p then weight 1 p else 0
private def wOff (p : ℕ) : ℕ := if 97 < p then weight 1 p else 0
private def wDiag (p : ℕ) : ℕ := if 97 < p ∧ p % 4 = 1 then weight 2 p else 0
private def oneDiag (p : ℕ) : ℕ := if p % 4 = 1 then 1 else 0

private def sieveStats (i : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let ps := primeBlock i
  (ps.length, (ps.map oneDiag).sum, (ps.map wI).sum, (ps.map wOff).sum, (ps.map wDiag).sum)

private theorem sieve_cert_0 : sieveStats 0 = sieveRows[0]! := by decide +kernel

private theorem sieve_cert_1 : sieveStats 1 = sieveRows[1]! := by decide +kernel

private theorem sieve_cert_2 : sieveStats 2 = sieveRows[2]! := by decide +kernel

private theorem sieve_cert_3 : sieveStats 3 = sieveRows[3]! := by decide +kernel

private theorem sieve_cert_4 : sieveStats 4 = sieveRows[4]! := by decide +kernel

private theorem sieve_cert_5 : sieveStats 5 = sieveRows[5]! := by decide +kernel

private theorem sieve_cert_6 : sieveStats 6 = sieveRows[6]! := by decide +kernel

private theorem sieve_cert_7 : sieveStats 7 = sieveRows[7]! := by decide +kernel

private theorem sieve_cert_8 : sieveStats 8 = sieveRows[8]! := by decide +kernel

private theorem sieve_cert_9 : sieveStats 9 = sieveRows[9]! := by decide +kernel

private theorem sieve_cert_10 : sieveStats 10 = sieveRows[10]! := by decide +kernel

private theorem sieve_cert_11 : sieveStats 11 = sieveRows[11]! := by decide +kernel

private theorem sieve_cert_12 : sieveStats 12 = sieveRows[12]! := by decide +kernel

private theorem sieve_cert_13 : sieveStats 13 = sieveRows[13]! := by decide +kernel

private theorem sieve_cert_14 : sieveStats 14 = sieveRows[14]! := by decide +kernel

private theorem sieve_cert_15 : sieveStats 15 = sieveRows[15]! := by decide +kernel

private theorem sieve_cert_16 : sieveStats 16 = sieveRows[16]! := by decide +kernel

private theorem sieve_cert_17 : sieveStats 17 = sieveRows[17]! := by decide +kernel

private theorem sieve_cert_18 : sieveStats 18 = sieveRows[18]! := by decide +kernel

private theorem sieve_cert_19 : sieveStats 19 = sieveRows[19]! := by decide +kernel

private theorem sieve_cert_20 : sieveStats 20 = sieveRows[20]! := by decide +kernel

private theorem sieve_cert_21 : sieveStats 21 = sieveRows[21]! := by decide +kernel

private theorem sieve_cert_22 : sieveStats 22 = sieveRows[22]! := by decide +kernel

private theorem sieve_cert_23 : sieveStats 23 = sieveRows[23]! := by decide +kernel

private theorem sieve_cert_24 : sieveStats 24 = sieveRows[24]! := by decide +kernel

private theorem sieve_cert_25 : sieveStats 25 = sieveRows[25]! := by decide +kernel

private theorem sieve_cert_26 : sieveStats 26 = sieveRows[26]! := by decide +kernel

private theorem sieve_cert_27 : sieveStats 27 = sieveRows[27]! := by decide +kernel

private theorem sieve_cert_28 : sieveStats 28 = sieveRows[28]! := by decide +kernel

private theorem sieve_cert_29 : sieveStats 29 = sieveRows[29]! := by decide +kernel

private theorem sieve_cert_30 : sieveStats 30 = sieveRows[30]! := by decide +kernel

private theorem sieve_cert_31 : sieveStats 31 = sieveRows[31]! := by decide +kernel

private theorem sieve_cert_32 : sieveStats 32 = sieveRows[32]! := by decide +kernel

private theorem sieve_cert_33 : sieveStats 33 = sieveRows[33]! := by decide +kernel

private theorem sieve_cert_34 : sieveStats 34 = sieveRows[34]! := by decide +kernel

private theorem sieve_cert_35 : sieveStats 35 = sieveRows[35]! := by decide +kernel

private theorem sieve_cert_36 : sieveStats 36 = sieveRows[36]! := by decide +kernel

private theorem sieve_cert_37 : sieveStats 37 = sieveRows[37]! := by decide +kernel

private theorem sieve_cert_38 : sieveStats 38 = sieveRows[38]! := by decide +kernel

private theorem sieve_cert_39 : sieveStats 39 = sieveRows[39]! := by decide +kernel

private theorem sieve_cert_40 : sieveStats 40 = sieveRows[40]! := by decide +kernel

private theorem sieve_cert_41 : sieveStats 41 = sieveRows[41]! := by decide +kernel

private theorem sieve_cert_42 : sieveStats 42 = sieveRows[42]! := by decide +kernel

private theorem sieve_cert_43 : sieveStats 43 = sieveRows[43]! := by decide +kernel

private theorem sieve_cert_44 : sieveStats 44 = sieveRows[44]! := by decide +kernel

private theorem sieve_cert_45 : sieveStats 45 = sieveRows[45]! := by decide +kernel

private theorem sieve_cert_46 : sieveStats 46 = sieveRows[46]! := by decide +kernel

private theorem sieve_cert_47 : sieveStats 47 = sieveRows[47]! := by decide +kernel

private theorem sieve_cert_48 : sieveStats 48 = sieveRows[48]! := by decide +kernel

private theorem sieve_cert_49 : sieveStats 49 = sieveRows[49]! := by decide +kernel

private theorem sieve_cert_50 : sieveStats 50 = sieveRows[50]! := by decide +kernel

private theorem sieve_cert_51 : sieveStats 51 = sieveRows[51]! := by decide +kernel

private theorem sieve_cert_52 : sieveStats 52 = sieveRows[52]! := by decide +kernel

private theorem sieve_cert_53 : sieveStats 53 = sieveRows[53]! := by decide +kernel

private theorem sieve_cert_54 : sieveStats 54 = sieveRows[54]! := by decide +kernel

private theorem sieve_cert_55 : sieveStats 55 = sieveRows[55]! := by decide +kernel

private theorem sieve_cert_56 : sieveStats 56 = sieveRows[56]! := by decide +kernel

private theorem sieve_cert_57 : sieveStats 57 = sieveRows[57]! := by decide +kernel

private theorem sieve_cert_58 : sieveStats 58 = sieveRows[58]! := by decide +kernel

private theorem sieve_cert_59 : sieveStats 59 = sieveRows[59]! := by decide +kernel

private theorem sieve_cert_60 : sieveStats 60 = sieveRows[60]! := by decide +kernel

private theorem sieve_cert_61 : sieveStats 61 = sieveRows[61]! := by decide +kernel

private theorem sieve_cert_62 : sieveStats 62 = sieveRows[62]! := by decide +kernel

private theorem sieve_cert_63 : sieveStats 63 = sieveRows[63]! := by decide +kernel

private theorem sieve_cert_64 : sieveStats 64 = sieveRows[64]! := by decide +kernel

private theorem sieve_cert_65 : sieveStats 65 = sieveRows[65]! := by decide +kernel

private theorem sieve_cert_66 : sieveStats 66 = sieveRows[66]! := by decide +kernel

private theorem sieve_cert_67 : sieveStats 67 = sieveRows[67]! := by decide +kernel

private theorem sieve_cert_68 : sieveStats 68 = sieveRows[68]! := by decide +kernel

private theorem sieve_cert_69 : sieveStats 69 = sieveRows[69]! := by decide +kernel

private theorem sieve_cert_70 : sieveStats 70 = sieveRows[70]! := by decide +kernel

private theorem sieve_cert_71 : sieveStats 71 = sieveRows[71]! := by decide +kernel

private theorem sieve_cert_72 : sieveStats 72 = sieveRows[72]! := by decide +kernel

private theorem sieve_cert_73 : sieveStats 73 = sieveRows[73]! := by decide +kernel

private theorem sieve_cert_74 : sieveStats 74 = sieveRows[74]! := by decide +kernel

private theorem sieve_cert_75 : sieveStats 75 = sieveRows[75]! := by decide +kernel

private theorem sieve_cert_76 : sieveStats 76 = sieveRows[76]! := by decide +kernel

private theorem sieve_cert_77 : sieveStats 77 = sieveRows[77]! := by decide +kernel

private theorem sieve_cert_78 : sieveStats 78 = sieveRows[78]! := by decide +kernel

private theorem sieve_cert_79 : sieveStats 79 = sieveRows[79]! := by decide +kernel

private theorem sieve_cert_80 : sieveStats 80 = sieveRows[80]! := by decide +kernel

private theorem sieve_cert_81 : sieveStats 81 = sieveRows[81]! := by decide +kernel

private theorem sieve_cert_82 : sieveStats 82 = sieveRows[82]! := by decide +kernel

private theorem sieve_cert_83 : sieveStats 83 = sieveRows[83]! := by decide +kernel

private theorem sieve_cert_84 : sieveStats 84 = sieveRows[84]! := by decide +kernel

private theorem sieve_cert_85 : sieveStats 85 = sieveRows[85]! := by decide +kernel

private theorem sieve_cert_86 : sieveStats 86 = sieveRows[86]! := by decide +kernel

private theorem sieve_cert_87 : sieveStats 87 = sieveRows[87]! := by decide +kernel

private theorem sieve_cert_88 : sieveStats 88 = sieveRows[88]! := by decide +kernel

private theorem sieve_cert_89 : sieveStats 89 = sieveRows[89]! := by decide +kernel

private theorem sieve_cert_90 : sieveStats 90 = sieveRows[90]! := by decide +kernel

private theorem sieve_cert_91 : sieveStats 91 = sieveRows[91]! := by decide +kernel

private theorem sieve_cert_92 : sieveStats 92 = sieveRows[92]! := by decide +kernel

private theorem sieve_cert_93 : sieveStats 93 = sieveRows[93]! := by decide +kernel

private theorem sieve_cert_94 : sieveStats 94 = sieveRows[94]! := by decide +kernel

private theorem sieve_cert_95 : sieveStats 95 = sieveRows[95]! := by decide +kernel

private theorem sieve_cert_96 : sieveStats 96 = sieveRows[96]! := by decide +kernel

private theorem sieve_cert_97 : sieveStats 97 = sieveRows[97]! := by decide +kernel

private theorem sieve_cert_98 : sieveStats 98 = sieveRows[98]! := by decide +kernel

private theorem sieve_cert_99 : sieveStats 99 = sieveRows[99]! := by decide +kernel

private theorem sieve_cert_100 : sieveStats 100 = sieveRows[100]! := by decide +kernel

private theorem sieve_cert_101 : sieveStats 101 = sieveRows[101]! := by decide +kernel

private theorem sieve_cert_102 : sieveStats 102 = sieveRows[102]! := by decide +kernel

private theorem sieve_cert_103 : sieveStats 103 = sieveRows[103]! := by decide +kernel

private theorem sieve_cert_104 : sieveStats 104 = sieveRows[104]! := by decide +kernel

private theorem sieve_cert_105 : sieveStats 105 = sieveRows[105]! := by decide +kernel

private theorem sieve_cert_106 : sieveStats 106 = sieveRows[106]! := by decide +kernel

private theorem sieve_cert_107 : sieveStats 107 = sieveRows[107]! := by decide +kernel

private theorem sieve_cert_108 : sieveStats 108 = sieveRows[108]! := by decide +kernel

private theorem sieve_cert_109 : sieveStats 109 = sieveRows[109]! := by decide +kernel

private theorem sieve_cert (i : Fin 110) : sieveStats i.val = sieveRows[i.val]! := by
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · exact sieve_cert_0
  · exact sieve_cert_1
  · exact sieve_cert_2
  · exact sieve_cert_3
  · exact sieve_cert_4
  · exact sieve_cert_5
  · exact sieve_cert_6
  · exact sieve_cert_7
  · exact sieve_cert_8
  · exact sieve_cert_9
  · exact sieve_cert_10
  · exact sieve_cert_11
  · exact sieve_cert_12
  · exact sieve_cert_13
  · exact sieve_cert_14
  · exact sieve_cert_15
  · exact sieve_cert_16
  · exact sieve_cert_17
  · exact sieve_cert_18
  · exact sieve_cert_19
  · exact sieve_cert_20
  · exact sieve_cert_21
  · exact sieve_cert_22
  · exact sieve_cert_23
  · exact sieve_cert_24
  · exact sieve_cert_25
  · exact sieve_cert_26
  · exact sieve_cert_27
  · exact sieve_cert_28
  · exact sieve_cert_29
  · exact sieve_cert_30
  · exact sieve_cert_31
  · exact sieve_cert_32
  · exact sieve_cert_33
  · exact sieve_cert_34
  · exact sieve_cert_35
  · exact sieve_cert_36
  · exact sieve_cert_37
  · exact sieve_cert_38
  · exact sieve_cert_39
  · exact sieve_cert_40
  · exact sieve_cert_41
  · exact sieve_cert_42
  · exact sieve_cert_43
  · exact sieve_cert_44
  · exact sieve_cert_45
  · exact sieve_cert_46
  · exact sieve_cert_47
  · exact sieve_cert_48
  · exact sieve_cert_49
  · exact sieve_cert_50
  · exact sieve_cert_51
  · exact sieve_cert_52
  · exact sieve_cert_53
  · exact sieve_cert_54
  · exact sieve_cert_55
  · exact sieve_cert_56
  · exact sieve_cert_57
  · exact sieve_cert_58
  · exact sieve_cert_59
  · exact sieve_cert_60
  · exact sieve_cert_61
  · exact sieve_cert_62
  · exact sieve_cert_63
  · exact sieve_cert_64
  · exact sieve_cert_65
  · exact sieve_cert_66
  · exact sieve_cert_67
  · exact sieve_cert_68
  · exact sieve_cert_69
  · exact sieve_cert_70
  · exact sieve_cert_71
  · exact sieve_cert_72
  · exact sieve_cert_73
  · exact sieve_cert_74
  · exact sieve_cert_75
  · exact sieve_cert_76
  · exact sieve_cert_77
  · exact sieve_cert_78
  · exact sieve_cert_79
  · exact sieve_cert_80
  · exact sieve_cert_81
  · exact sieve_cert_82
  · exact sieve_cert_83
  · exact sieve_cert_84
  · exact sieve_cert_85
  · exact sieve_cert_86
  · exact sieve_cert_87
  · exact sieve_cert_88
  · exact sieve_cert_89
  · exact sieve_cert_90
  · exact sieve_cert_91
  · exact sieve_cert_92
  · exact sieve_cert_93
  · exact sieve_cert_94
  · exact sieve_cert_95
  · exact sieve_cert_96
  · exact sieve_cert_97
  · exact sieve_cert_98
  · exact sieve_cert_99
  · exact sieve_cert_100
  · exact sieve_cert_101
  · exact sieve_cert_102
  · exact sieve_cert_103
  · exact sieve_cert_104
  · exact sieve_cert_105
  · exact sieve_cert_106
  · exact sieve_cert_107
  · exact sieve_cert_108
  · exact sieve_cert_109

private theorem sum_blocks {Q : Finset ℕ} (f : ℕ → ℕ) {m : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p < 512*m) :
    ∑ p ∈ Q, f p ≤ ∑ i ∈ range m, ((primeBlock i).map f).sum := by
  have hm : ∀ p ∈ Q, p / 512 ∈ range m := fun p hp => mem_range.mpr (by have := (hQ p hp).2; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hm f]
  apply Finset.sum_le_sum
  intro i hi
  have sub : Q.filter (fun p => p / 512 = i) ⊆ (primeBlock i).toFinset := by
    intro p hp
    obtain ⟨hq, hiq⟩ := mem_filter.mp hp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range'.mpr ⟨p - 512*i, by omega, by omega⟩, candidate_of_prime (hQ p hq).1⟩)
  have hnd : (primeBlock i).Nodup := (List.nodup_range' ..).filter _
  rw [← List.sum_toFinset _ hnd]
  exact sum_le_sum_of_subset sub

private theorem row_sums (Q : Finset ℕ) {m : ℕ} (hm : m ≤ 110)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p < 512*m) :
    Q.card ≤ ∑ i ∈ range m, (sieveRows[i]!).1 ∧
    ∑ p ∈ Q, oneDiag p ≤ ∑ i ∈ range m, (sieveRows[i]!).2.1 ∧
    ∑ p ∈ Q, wI p ≤ ∑ i ∈ range m, (sieveRows[i]!).2.2.1 ∧
    ∑ p ∈ Q, wOff p ≤ ∑ i ∈ range m, (sieveRows[i]!).2.2.2.1 ∧
    ∑ p ∈ Q, wDiag p ≤ ∑ i ∈ range m, (sieveRows[i]!).2.2.2.2 := by
  have rows (i : ℕ) (hi : i ∈ range m) : sieveStats i = sieveRows[i]! :=
    sieve_cert ⟨i, (mem_range.mp hi).trans_le hm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sum_const, smul_eq_mul, mul_one] using
      (sum_blocks (fun _ => 1) hQ).trans (le_of_eq (sum_congr rfl fun i hi => by
        simpa [sieveStats] using congrArg Prod.fst (rows i hi)))
  · exact (sum_blocks oneDiag hQ).trans (le_of_eq (sum_congr rfl fun i hi =>
      congrArg (fun x => x.2.1) (rows i hi)))
  · exact (sum_blocks wI hQ).trans (le_of_eq (sum_congr rfl fun i hi =>
      congrArg (fun x => x.2.2.1) (rows i hi)))
  · exact (sum_blocks wOff hQ).trans (le_of_eq (sum_congr rfl fun i hi =>
      congrArg (fun x => x.2.2.2.1) (rows i hi)))
  · exact (sum_blocks wDiag hQ).trans (le_of_eq (sum_congr rfl fun i hi =>
      congrArg (fun x => x.2.2.2.2) (rows i hi)))

private def rowSum (n : ℕ) (f : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ) : ℕ :=
  ((List.range n).map (fun i => f (sieveRows[i]!))).sum

private theorem rowSum_eq (n : ℕ) (f : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ) :
    ∑ i ∈ range n, f sieveRows[i]! = rowSum n f := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rfl

private theorem count_cert : ∀ i : Fin 110,
    (512*32*i.val ≤ 1792580 →
      1000000 * rowSum (i.val+1) Prod.fst ≤ 3500 * max 986747 (512*32*i.val)) ∧
    (512*42*i.val ≤ 1792580 →
      1000000 * rowSum (i.val+1) (fun x => x.2.1) ≤ 1450 * max 986747 (512*42*i.val)) := by
  decide +kernel

private theorem prime_count {N : ℕ} (hn : 986747 ≤ N) (hN : N ≤ 1792580)
    (Q : Finset ℕ) (hq : ∀ p ∈ Q, p.Prime ∧ 32*p ≤ N) :
    1000000 * Q.card ≤ 3500 * N := by
  let i := N / (512*32)
  have hi : i < 110 := by dsimp [i]; omega
  have hiN : 512*32*i ≤ N := by dsimp [i]; omega
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p < 512*(i+1) :=
    ⟨(hq p hp).1, by dsimp [i]; have := (hq p hp).2; omega⟩
  have hcard := (row_sums Q (by omega) hQ).1
  rw [rowSum_eq] at hcard
  exact (Nat.mul_le_mul_left _ hcard).trans
    (((count_cert ⟨i, hi⟩).1 (hiN.trans hN)).trans (Nat.mul_le_mul_left _ (max_le hn hiN)))

private theorem diag_count {N : ℕ} (hn : 986747 ≤ N) (hN : N ≤ 1792580)
    (Q : Finset ℕ) (hq : ∀ p ∈ Q, p.Prime ∧ 42*p ≤ N ∧ p % 4 = 1) :
    1000000 * Q.card ≤ 1450 * N := by
  let i := N / (512*42)
  have hi : i < 110 := by dsimp [i]; omega
  have hiN : 512*42*i ≤ N := by dsimp [i]; omega
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p < 512*(i+1) :=
    ⟨(hq p hp).1, by dsimp [i]; have := (hq p hp).2.1; omega⟩
  have hcard := (row_sums Q (by omega) hQ).2.1
  have he : ∑ p ∈ Q, oneDiag p = Q.card := by
    rw [show ∑ p ∈ Q, oneDiag p = ∑ _p ∈ Q, 1 by
      apply sum_congr rfl; intro p hp; simp [oneDiag, (hq p hp).2.2]]
    simp
  rw [he, rowSum_eq _ (fun x => x.2.1)] at hcard
  exact (Nat.mul_le_mul_left _ hcard).trans
    (((count_cert ⟨i, hi⟩).2 (hiN.trans hN)).trans (Nat.mul_le_mul_left _ (max_le hn hiN)))

private theorem global_weights (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p < 56320) :
    ∑ p ∈ Q, wI p ≤ 51500000 ∧ ∑ p ∈ Q, wOff p ≤ 1820000 ∧ ∑ p ∈ Q, wDiag p ≤ 1755000 := by
  obtain ⟨_, _, hi, ho, hd⟩ := row_sums Q (m := 110) (by decide) hQ
  rw [rowSum_eq _ (fun x => x.2.2.1)] at hi
  rw [rowSum_eq _ (fun x => x.2.2.2.1)] at ho
  rw [rowSum_eq _ (fun x => x.2.2.2.2)] at hd
  exact ⟨hi.trans (by decide +kernel), ho.trans (by decide +kernel), hd.trans (by decide +kernel)⟩

private theorem small_diag_count (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p < 2048 ∧ p % 4 = 1) : Q.card ≤ 156 := by
  have hs := (row_sums Q (m := 4) (by decide) (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)).2.1
  have he : ∑ p ∈ Q, oneDiag p = Q.card := by
    rw [show ∑ p ∈ Q, oneDiag p = ∑ _p ∈ Q, 1 by
      apply sum_congr rfl; intro p hp; simp [oneDiag, (hQ p hp).2.2]]
    simp
  rw [he, rowSum_eq _ (fun x => x.2.1)] at hs
  exact hs.trans (by decide +kernel)

private theorem scaled_sieve {ι : Type} {S : Finset ℕ} {P : Finset ι} (T : ι → Finset ℕ)
    (C L : ℕ) (W E : ι → ℕ) (hS : S ⊆ P.biUnion T)
    (hT : ∀ p ∈ P, C*(T p).card ≤ L*W p + C*E p) :
    C*S.card ≤ L*(∑ p ∈ P, W p) + C*(∑ p ∈ P, E p) := by
  calc
    C*S.card ≤ C*(P.biUnion T).card := Nat.mul_le_mul_left _ (card_le_card hS)
    _ ≤ C*(∑ p ∈ P, (T p).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = (∑ p ∈ P, C*(T p).card) := Finset.mul_sum ..
    _ ≤ (∑ p ∈ P, (L*W p + C*E p)) := sum_le_sum hT
    _ = _ := by rw [sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

private theorem scale_div {l q c k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    (c*k*scale) * (l/(c*(q*q))) ≤ l * weight k q := by
  have ha := Nat.mul_le_mul_left (c*(l/(c*(q*q)))) (weight_ge hk hq)
  have hb := Nat.mul_le_mul_left (weight k q) (Nat.div_mul_le_self l (c*(q*q)))
  have hh : ((c*k*scale) * (l/(c*(q*q)))) * (q*q) ≤ (l*weight k q) * (q*q) := by
    nlinarith only [ha, Nat.mul_le_mul_right (q*q) hb]
  exact Nat.le_of_mul_le_mul_right hh (by positivity)

private def offPart (S : Finset ℕ) (b p : ℕ) : Finset ℕ :=
  S.filter (fun a => p*p ∣ a*b+1)

private theorem off_part_mod {S : Finset ℕ} {L N b r p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hI : S ⊆ Icc L N) (hr : ∀ a ∈ S, a % 25 = r) :
    (offPart S b p).card ≤ (N-L)/(25*(p*p))+1 := by
  refine card_interval (fun a ha => hI (mem_filter.mp ha).1) (fun a ha c hc => ?_)
  have hcop : Nat.Coprime 25 (p*p) := by
    have hc : Nat.Coprime 5 p := Nat.prime_five.coprime_iff_not_dvd.mpr
      (fun h => hp5 (((Nat.dvd_prime hp).mp h).resolve_left (by decide)).symm)
    simpa [pow_two] using (hc.pow_left 2).pow_right 2
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨(hr a (mem_filter.mp ha).1).trans (hr c (mem_filter.mp hc).1).symm,
      off_modEq hp (mem_filter.mp ha).2 (mem_filter.mp hc).2⟩

private theorem residue_exists {S : Finset ℕ} (b p : ℕ) (hp : p.Prime) :
    ∃ r : Fin (p*p), ∀ a ∈ offPart S b p, a % (p*p) = r.val := by
  by_cases hn : (offPart S b p).Nonempty
  · obtain ⟨a, ha⟩ := hn
    exact ⟨⟨a % (p*p), Nat.mod_lt _ (Nat.mul_pos hp.pos hp.pos)⟩, fun c hc =>
      off_modEq hp (mem_filter.mp hc).2 (mem_filter.mp ha).2⟩
  · exact ⟨⟨0, Nat.mul_pos hp.pos hp.pos⟩, fun _ ha => (hn ⟨_, ha⟩).elim⟩

private theorem wheel_bound {S : Finset ℕ} {L N b r : ℕ}
    (hI : S ⊆ Icc L N) (hr : ∀ a ∈ S, a % 25 = r) :
    ((offPart S b 2) ∪ (offPart S b 3)).card ≤ 12 * ((N-L)/900+1) := by
  obtain ⟨r₂, h₂⟩ := residue_exists b 2 Nat.prime_two (S := S)
  obtain ⟨r₃, h₃⟩ := residue_exists b 3 Nat.prime_three (S := S)
  let W := (range 36).filter (fun x => x % 4 = r₂.val ∨ x % 9 = r₃.val)
  have chk : ∀ i : Fin 4, ∀ j : Fin 9,
      ((range 36).filter (fun x => x % 4 = i.val ∨ x % 9 = j.val)).card ≤ 12 := by decide +kernel
  let T (t : ℕ) := S.filter (fun a => a % 36 = t)
  have sub : offPart S b 2 ∪ offPart S b 3 ⊆ W.biUnion T := by
    intro a ha
    have hs : a ∈ S := (mem_union.mp ha).elim (fun h => (mem_filter.mp h).1)
      (fun h => (mem_filter.mp h).1)
    refine mem_biUnion.mpr ⟨a%36, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, mem_filter.mpr ⟨hs, rfl⟩⟩
    rcases mem_union.mp ha with h | h
    · exact Or.inl (by have := h₂ a h; omega)
    · exact Or.inr (by have := h₃ a h; omega)
  calc
    _ ≤ (W.biUnion T).card := card_le_card sub
    _ ≤ ∑ t ∈ W, (T t).card := card_biUnion_le
    _ ≤ (∑ _t ∈ W, ((N-L)/900+1)) := by
      apply sum_le_sum
      intro t _
      apply card_interval (fun a ha => hI (mem_filter.mp ha).1)
      intro a ha c hc
      exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 36)).mp
        ⟨(hr a (mem_filter.mp ha).1).trans (hr c (mem_filter.mp hc).1).symm,
          (mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm⟩
    _ ≤ _ := by
      simp only [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (chk r₂ r₃)

private theorem cross_bound {N b L r : ℕ} (hN₀ : 986747 ≤ N) (hN₁ : N ≤ 1792580)
    (hb : 0 < b) (hbN : b ≤ N) (hb5 : ¬ 5 ∣ b)
    (S : Finset ℕ) (hI : S ⊆ Icc L N) (hr : ∀ a ∈ S, a % 25 = r)
    (hc : ∀ a ∈ S, (a*b+1) % 25 = 2) (hs : ∀ a ∈ S, ¬ Squarefree (a*b+1)) :
    1000000*S.card ≤ 15400*(N-L)+3500*N+14500*b+76000000 := by
  classical
  let Q := (Nat.primesLE (N/32)).filter (fun p => 5 < p)
  let R := offPart S b 2 ∪ offPart S b 3
  let U := S.filter (fun a => ∃ p, p.Prime ∧ N < 32*p ∧ p*p ∣ a*b+1)
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 32*p ≤ N ∧ 5 < p := by
    obtain ⟨hp', hgt⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Nat.mem_primesLE.mp hp'
    exact ⟨h2, by omega, hgt⟩
  have sub : S ⊆ R ∪ Q.biUnion (offPart S b) ∪ U := by
    intro a ha
    obtain ⟨p, hp, hd⟩ := square_witness (hs a ha)
    by_cases h : 32*p ≤ N
    · apply mem_union_left
      by_cases hl : 5 < p
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨by omega, hp⟩, hl⟩, mem_filter.mpr ⟨ha, hd⟩⟩)
      · have h5 : p ≠ 5 := by
          intro h5
          subst p
          have hzero := Nat.mod_eq_zero_of_dvd hd
          have ht := hc a ha
          omega
        have h23 : p = 2 ∨ p = 3 := by
          have h := hp.two_le
          interval_cases p <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime 4) hp) | contradiction
        rcases h23 with rfl | rfl
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha, hd⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha, hd⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨ha, p, hp, by omega, hd⟩)
  have big := large_off (cross := true) hN₀ hN₁ hb hbN (fun _ => hb5) (by simp) U
    (fun a ha => ⟨(mem_Icc.mp (hI (mem_filter.mp ha).1)).2, (mem_filter.mp ha).2⟩)
    (fun _ a ha => hc a (mem_filter.mp ha).1)
  change U.card ≤ 145*b/10000+64 at big
  have wheel := wheel_bound (b := b) hI hr
  have H := scaled_sieve (offPart S b) (25*scale) (N-L) wI (fun _ => 1)
    (Subset.rfl : Q.biUnion (offPart S b) ⊆ Q.biUnion (offPart S b)) (fun p hp => by
      have ⟨hpr, _, hlt⟩ := hQ p hp
      have h := Nat.mul_le_mul_left (25*scale) (off_part_mod (b := b) hpr (by omega) hI hr)
      have hd := scale_div (l := N-L) (c := 25) (k := 1) hpr.pos (by decide)
      rw [wI, if_pos hlt]
      simpa only [Nat.mul_add, Nat.mul_one] using h.trans (Nat.add_le_add_right hd (25*scale)))
  have W := (global_weights Q (fun p hp => ⟨(hQ p hp).1, by have := (hQ p hp).2.1; omega⟩)).1
  have hc' := prime_count hN₀ hN₁ Q (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
  simp only [sum_const, smul_eq_mul, mul_one] at H
  have hw := Nat.mul_le_mul_left (N-L) W
  have hs' := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  change S.card ≤ (offPart S b 2 ∪ offPart S b 3).card + (Q.biUnion (offPart S b)).card + U.card at hs'
  have hwheel : 900*((N-L)/900) ≤ N-L := Nat.mul_div_le _ _
  have hbdiv : 10000*(145*b/10000) ≤ 145*b := Nat.mul_div_le _ _
  unfold scale at H
  omega

private theorem caseIb {N b b' : ℕ} (hN₀ : 986747 ≤ N) (hN₁ : N ≤ 1792580)
    (hb : 0 < b) (hbN : b ≤ N) (h7 : b % 25 = 7)
    (hb' : 0 < b') (hb'N : b' ≤ N) (h18 : b' % 25 = 18) :
    ((Icc 1 N).filter (fun a => (a % 25 = 18 ∧ b' ≤ a) ∧ ¬ Squarefree (a*b+1))).card +
    ((Icc 1 N).filter (fun a => (a % 25 = 7 ∧ b ≤ a) ∧ ¬ Squarefree (a*b'+1))).card
      ≤ (N+18)/25 := by
  let A := (Icc 1 N).filter (fun a => (a % 25 = 18 ∧ b' ≤ a) ∧ ¬ Squarefree (a*b+1))
  let B := (Icc 1 N).filter (fun a => (a % 25 = 7 ∧ b ≤ a) ∧ ¬ Squarefree (a*b'+1))
  have hA := cross_bound hN₀ hN₁ hb hbN (by omega) A
    (fun a ha => mem_Icc.mpr ⟨(mem_filter.mp ha).2.1.2, (mem_Icc.mp (mem_filter.mp ha).1).2⟩)
    (fun a ha => (mem_filter.mp ha).2.1.1)
    (fun a ha => cross_mod (Or.inr ⟨(mem_filter.mp ha).2.1.1,h7⟩))
    (fun a ha => (mem_filter.mp ha).2.2)
  have hB := cross_bound hN₀ hN₁ hb' hb'N (by omega) B
    (fun a ha => mem_Icc.mpr ⟨(mem_filter.mp ha).2.1.2, (mem_Icc.mp (mem_filter.mp ha).1).2⟩)
    (fun a ha => (mem_filter.mp ha).2.1.1)
    (fun a ha => cross_mod (Or.inl ⟨(mem_filter.mp ha).2.1.1,h18⟩))
    (fun a ha => (mem_filter.mp ha).2.2)
  change A.card + B.card ≤ _
  omega

private theorem diag_sign {x y p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hx : p*p ∣ x*x+1) (hy : p*p ∣ y*y+1) :
    (p : ℤ)^2 ∣ (y : ℤ)-(x : ℤ) ∨ (p : ℤ)^2 ∣ (y : ℤ)+(x : ℤ) := by
  have hxz : (p : ℤ)^2 ∣ (x : ℤ)^2+1 := by exact_mod_cast (show p^2 ∣ x^2+1 by simpa [pow_two] using hx)
  have hyz : (p : ℤ)^2 ∣ (y : ℤ)^2+1 := by exact_mod_cast (show p^2 ∣ y^2+1 by simpa [pow_two] using hy)
  have hd : (p : ℤ)^2 ∣ ((y : ℤ)-(x : ℤ))*((y : ℤ)+(x : ℤ)) := by
    rw [show ((y : ℤ)-(x : ℤ))*((y : ℤ)+(x : ℤ)) = ((y : ℤ)^2+1)-((x : ℤ)^2+1) by ring]
    exact dvd_sub hyz hxz
  have hpz := Nat.prime_iff_prime_int.mp hp
  by_cases h : (p : ℤ) ∣ (y : ℤ)-(x : ℤ)
  · left
    apply hpz.pow_dvd_of_dvd_mul_right 2 _ hd
    intro h'
    have h2x : (p : ℤ) ∣ 2*(x : ℤ) := by
      rw [show 2*(x : ℤ) = ((y : ℤ)+(x : ℤ))-((y : ℤ)-(x : ℤ)) by ring]
      exact dvd_sub h' h
    have hh : p ∣ 2*x := by exact_mod_cast h2x
    rcases hp.dvd_mul.mp hh with h2 | hpx
    · exact hp₂ ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
    · exact square_no_dvd hp hpx hx
  · exact Or.inr (hpz.pow_dvd_of_dvd_mul_left 2 h hd)

private theorem diag_classes {S : Finset ℕ} {L N m p : ℕ}
    (hI : S ⊆ Icc L N) (hp : p.Prime) (hp₂ : p ≠ 2) (hcop : Nat.Coprime m (p*p))
    (hm : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD m]) (hd : ∀ a ∈ S, p*p ∣ a*a+1) :
    S.card ≤ 2*((N-L)/(m*(p*p))+1) := by
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx⟩ := hS
    let A := S.filter (fun a : ℕ => (p : ℤ)^2 ∣ (a : ℤ)-(x : ℤ))
    let B := S.filter (fun a : ℕ => (p : ℤ)^2 ∣ (a : ℤ)+(x : ℤ))
    have cover : S ⊆ A ∪ B := by
      intro a ha
      rcases diag_sign hp hp₂ (hd x hx) (hd a ha) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
    have hA := card_interval (m := m*(p*p))
      (S := A) (fun a ha => hI (mem_filter.mp ha).1) (fun a ha b hb => by
        obtain ⟨ha', ha₀⟩ := mem_filter.mp ha
        obtain ⟨hb', hb₀⟩ := mem_filter.mp hb
        apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        refine ⟨hm a ha' b hb', Nat.modEq_iff_dvd.mpr ?_⟩
        push_cast
        rw [← pow_two, show (b : ℤ)-(a : ℤ) = ((b : ℤ)-(x : ℤ))-((a : ℤ)-(x : ℤ)) by ring]
        exact dvd_sub hb₀ ha₀)
    have hB := card_interval (m := m*(p*p))
      (S := B) (fun a ha => hI (mem_filter.mp ha).1) (fun a ha b hb => by
        obtain ⟨ha', ha₀⟩ := mem_filter.mp ha
        obtain ⟨hb', hb₀⟩ := mem_filter.mp hb
        apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        refine ⟨hm a ha' b hb', Nat.modEq_iff_dvd.mpr ?_⟩
        push_cast
        rw [← pow_two, show (b : ℤ)-(a : ℤ) = ((b : ℤ)+(x : ℤ))-((a : ℤ)+(x : ℤ)) by ring]
        exact dvd_sub hb₀ ha₀)
    have h := (card_le_card cover).trans (card_union_le _ _)
    omega
  · simp [not_nonempty_iff_eq_empty.mp hS]

private theorem diag_one {S : Finset ℕ} {N p : ℕ}
    (hI : S ⊆ Icc 1 N) (hp : p.Prime) (hp₂ : p ≠ 2) (hl : 2*N < p*p)
    (hd : ∀ a ∈ S, p*p ∣ a*a+1) : S.card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha₀, haN⟩ := mem_Icc.mp (hI ha)
  obtain ⟨hb₀, hbN⟩ := mem_Icc.mp (hI hb)
  rcases diag_sign hp hp₂ (hd a ha) (hd b hb) with h | h
  · have hm : a ≡ b [MOD p*p] := Nat.modEq_iff_dvd.mpr (by simpa [pow_two] using h)
    change a % (p*p) = b % (p*p) at hm
    simpa [Nat.mod_eq_of_lt (show a < p*p by omega), Nat.mod_eq_of_lt (show b < p*p by omega)] using hm
  · have hdv : p*p ∣ a+b := by exact_mod_cast (show (p : ℤ)*(p : ℤ) ∣ (a : ℤ)+(b : ℤ) by simpa [pow_two, add_comm] using h)
    have := Nat.le_of_dvd (show 0 < a+b by omega) hdv
    omega

private theorem diag_prime {x p : ℕ} (hstar : x % 25 ≠ 7 ∧ x % 25 ≠ 18)
    (hp : p.Prime) (hd : p*p ∣ x*x+1) : p % 4 = 1 ∧ 13 ≤ p := by
  have no2 : p ≠ 2 := by
    rintro rfl
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [show 2*2=4 by decide, mul_add_mod] at h
    have hl := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases (x%4) <;> contradiction
  have no5 : p ≠ 5 := by
    rintro rfl
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [show 5*5=25 by decide, mul_add_mod] at h
    have test : ∀ x : Fin 25, (x.val*x.val+1)%25=0 → x.val=7 ∨ x.val=18 := by decide
    exact (test ⟨x%25, Nat.mod_lt _ (by decide)⟩ h).elim hstar.1 hstar.2
  have no3 : p % 4 ≠ 3 := by
    let : Fact p.Prime := ⟨hp⟩
    apply (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp
    refine ⟨(x : ZMod p), ?_⟩
    have hz := (ZMod.natCast_eq_zero_iff (x*x+1) p).mpr ((dvd_mul_left p p).trans hd)
    push_cast at hz
    linear_combination -hz
  have h4 : p % 4 = 1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two no2); omega
  refine ⟨h4, ?_⟩
  by_contra! h
  have hlo := hp.two_le
  interval_cases p <;> contradiction

private def diagPart (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun a => p*p ∣ a*a+1)

private theorem medium_diag {N : ℕ} (hn : 986747 ≤ N) (hN : N ≤ 1792580)
    (S : Finset ℕ) (hI : S ⊆ Icc 1 N)
    (hd : ∀ a ∈ S, ∃ p, p.Prime ∧ p % 4 = 1 ∧ 97 < p ∧ 42*p ≤ N ∧ p*p ∣ a*a+1) :
    scale*S.card ≤ 3205000*N + scale*156 := by
  let Q := (Nat.primesLE (N/42)).filter (fun p => 97 < p ∧ p % 4 = 1)
  let E (p : ℕ) : ℕ := if p*p ≤ 2*N then 2 else 1
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 42*p ≤ N ∧ 97 < p ∧ p%4=1 := ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,
    show 42*p ≤ N by have := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1; omega, (mem_filter.mp hp).2⟩
  have sub : S ⊆ Q.biUnion (diagPart S) := by
    intro a ha
    obtain ⟨p,hp,h4,hl,hr,hdiv⟩ := hd a ha
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,hl,h4⟩,
      mem_filter.mpr ⟨ha,hdiv⟩⟩
  have H := scaled_sieve (diagPart S) scale N wDiag E sub (fun p hp => by
    obtain ⟨hpr, _, hl, h4⟩ := hQ p hp
    have hf : diagPart S p ⊆ Icc 1 N := fun a ha => hI (mem_filter.mp ha).1
    rw [wDiag, if_pos ⟨hl,h4⟩]
    by_cases hsmall : p*p ≤ 2*N
    · have h := diag_classes (m := 1) hf hpr (by omega) (Nat.coprime_one_left _)
        (fun a _ b _ => (Nat.mod_one a).trans (Nat.mod_one b).symm) (fun a ha => (mem_filter.mp ha).2)
      have hi := scale_div (l := N) (c := 1) (k := 2) hpr.pos (by decide)
      simp only [E, if_pos hsmall]
      simp only [one_mul] at h hi
      have hh := Nat.mul_le_mul_left scale h
      have hm := Nat.div_le_div_right (c := p*p) (Nat.sub_le N 1)
      nlinarith only [hh, hi, Nat.mul_le_mul_left (scale*2) hm]
    · have h := diag_one hf hpr (by omega) (by omega) (fun a ha => (mem_filter.mp ha).2)
      exact (Nat.mul_le_mul_left scale h).trans (by simp [E,hsmall]))
  have hE : ∑ p ∈ Q, E p ≤ Q.card + 156 := by
    let Q' := Q.filter (fun p => p*p ≤ 2*N)
    have hsmall := small_diag_count Q' (fun p hp => by
      obtain ⟨hq, hs⟩ := mem_filter.mp hp
      refine ⟨(hQ p hq).1, ?_, (hQ p hq).2.2.2⟩
      by_contra! h
      have := Nat.mul_le_mul h h
      nlinarith only [this, hs, hN])
    have he : ∑ p ∈ Q, E p = Q.card+Q'.card := by
      have H' : ∑ p ∈ Q, E p = ∑ p ∈ Q, (1 + if p*p ≤ 2*N then 1 else 0) := by
        apply sum_congr rfl
        intro p _
        unfold E
        split <;> rfl
      rw [H', sum_add_distrib, ← Finset.sum_filter]
      simp [Q']
    omega
  have hw := (global_weights Q (fun p hp => ⟨(hQ p hp).1, by have := (hQ p hp).2.1; omega⟩)).2.2
  have hcard := diag_count hn hN Q (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1, (hQ p hp).2.2.2⟩)
  have hh1 := Nat.mul_le_mul_left N hw
  have hh2 := Nat.mul_le_mul_left scale hE
  unfold scale at H hh2 ⊢
  omega

private theorem pell_gap {x y p q d : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hd : 2 ≤ d)
    (hx : d*p^2 = x^2+1) (hy : d*q^2 = y^2+1) : 2*p < q ∧ x < q := by
  have hxz : (d : ℤ)*(p : ℤ)^2 = (x : ℤ)^2+1 := by exact_mod_cast hx
  have hyz : (d : ℤ)*(q : ℤ)^2 = (y : ℤ)^2+1 := by exact_mod_cast hy
  have eq : ((y : ℤ)*p-x*q)*((y : ℤ)*p+x*q) = (q : ℤ)^2-(p : ℤ)^2 := by
    linear_combination (q : ℤ)^2*hxz - (p : ℤ)^2*hyz
  have hxp : p < x := by
    by_contra! h
    have H := Nat.pow_le_pow_left h 2
    have J := Nat.mul_le_mul_right (p^2) hd
    have K := Nat.pow_le_pow_left hp 2
    nlinarith only [H,J,K,hx]
  have hyq : q < y := by
    by_contra! h
    have H := Nat.pow_le_pow_left h 2
    have J := Nat.mul_le_mul_right (q^2) hd
    have K := Nat.pow_le_pow_left (show 2 ≤ q by omega) 2
    nlinarith only [H,J,K,hy]
  have hpos : (0 : ℤ) < (q : ℤ)^2-(p : ℤ)^2 := by
    apply sub_pos.mpr
    exact_mod_cast (Nat.pow_lt_pow_left hpq (by decide : 2 ≠ 0) : p^2 < q^2)
  have hp0 : 0 < p := by omega
  have hy0 : 0 < y := by omega
  have hyp : (0 : ℤ) < (y : ℤ)*p := by positivity
  have hs : (0 : ℤ) < (y : ℤ)*p+x*q := by positivity
  have h : (1 : ℤ) ≤ (y : ℤ)*p-x*q := by
    have := pos_of_mul_pos_left (eq ▸ hpos) hs.le
    omega
  have hsum : (y : ℤ)*p+x*q ≤ (q : ℤ)^2-(p : ℤ)^2 := by
    rw [← eq]
    simpa using mul_le_mul_of_nonneg_right h hs.le
  have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (show 0 < p by omega)
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  have exp : (2*(p : ℤ)*q) < (y : ℤ)*p+x*q := by
    have E := mul_lt_mul_of_pos_right (show (p : ℤ) < x by exact_mod_cast hxp) hqz
    have F := mul_lt_mul_of_pos_right (show (q : ℤ) < y by exact_mod_cast hyq) hpz
    linarith
  constructor
  · by_contra! bad
    have hh := Nat.mul_le_mul_right q bad
    have hhZ : (q : ℤ)*q ≤ 2*(p : ℤ)*q := by exact_mod_cast hh
    nlinarith only [hhZ,exp,hsum,sq_nonneg (p : ℤ)]
  · by_contra! bad
    have hh := Nat.mul_le_mul_right q bad
    have hz : (q : ℤ)*q ≤ (x : ℤ)*q := by exact_mod_cast hh
    nlinarith only [hz,hsum,sq_nonneg (p : ℤ),hyp]

private theorem large_diag {N : ℕ} (hn : 986747 ≤ N) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ ∃ p, p.Prime ∧ p % 4 = 1 ∧ N < 42*p ∧ p*p ∣ a*a+1) :
    S.card ≤ 882 := by
  classical
  let p (a : ℕ) := if h : a ∈ S then (hS a h).2.choose else 0
  have hp (a : ℕ) (ha : a ∈ S) : (p a).Prime ∧ p a % 4 = 1 ∧ N < 42*p a ∧ p a*p a ∣ a*a+1 := by
    simpa [p, ha] using (hS a ha).2.choose_spec
  let d (a : ℕ) := (a*a+1)/(p a)^2
  have eq (a : ℕ) (ha : a ∈ S) : d a * (p a)^2 = a^2+1 := by
    simpa [d,pow_two] using Nat.div_mul_cancel (hp a ha).2.2.2
  have d₂ (a : ℕ) (ha : a ∈ S) : 2 ≤ d a := by
    have e := eq a ha
    have h := (mem_Icc.mp (hS a ha).1).1
    by_contra! hn
    rcases (show d a = 0 ∨ d a = 1 by omega) with hz | ho
    · simp [hz] at e
    · rw [ho, one_mul] at e
      have hlt : a < p a := by
        by_contra! bad
        have := Nat.pow_le_pow_left bad 2
        omega
      have hbig := Nat.pow_le_pow_left (show a+1 ≤ p a by omega) 2
      nlinarith only [hbig,e,h]
  have ple (a : ℕ) (ha : a ∈ S) : p a ≤ a := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show a+1 ≤ p a by omega) 2
    have h'' := Nat.mul_le_mul_right ((p a)^2) (d₂ a ha)
    nlinarith only [h',h'',eq a ha, Nat.zero_le a]
  have dle (a : ℕ) (ha : a ∈ S) : d a ≤ 1764 := by
    have h := (mem_Icc.mp (hS a ha).1).2
    by_contra! hd
    have E := Nat.mul_le_mul_right ((p a)^2) (show 1765 ≤ d a by omega)
    have F := Nat.pow_le_pow_left (show N+1 ≤ 42*p a from (hp a ha).2.2.1) 2
    have G := Nat.pow_le_pow_left h 2
    nlinarith only [E,F,G,eq a ha,Nat.zero_le N,Nat.zero_le ((p a)^2)]
  let D := (Icc 1 1764).filter (fun d => d%3 ≠ 0 ∧ (d%4 = 1 ∨ d%4 = 2))
  have Dmem (a : ℕ) (ha : a ∈ S) : d a ∈ D := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := d₂ a ha; omega, dle a ha⟩, ?_, ?_⟩
    · intro hd
      have h := congrArg (· % 3) (eq a ha)
      rw [mul_sq_mod, hd, zero_mul] at h
      simp only [Nat.zero_mod] at h
      rw [pow_two, mul_add_mod] at h
      have k := Nat.mod_lt a (by decide : 0 < 3)
      interval_cases (a%3) <;> contradiction
    · have h := congrArg (· % 4) (eq a ha)
      rw [mul_sq_mod, (hp a ha).2.1, one_pow, mul_one, Nat.mod_mod, pow_two, mul_add_mod] at h
      have k := Nat.mod_lt a (by decide : 0 < 4)
      interval_cases (a%4) <;> omega
  have cap (u : ℕ) (hu : u ∈ D) :
      (S.filter (fun a => d a = u)).card ≤ 1 + (if u < 43 then 6 else 0) := by
    let T := S.filter (fun a => d a = u)
    have eq' (a : ℕ) (ha : a ∈ T) : u*(p a)^2 = a^2+1 :=
      (mem_filter.mp ha).2 ▸ eq a (mem_filter.mp ha).1
    have inj {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) (h : p x = p y) : x = y := by
      have hh := eq' x hx
      rw [h,eq' y hy] at hh
      exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega)
    have best {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) (h : p x < p y) :=
      pell_gap (hp x (mem_filter.mp hx).1).1.two_le h
        ((mem_filter.mp hx).2 ▸ d₂ x (mem_filter.mp hx).1) (eq' x hx) (eq' y hy)
    by_cases hsmall : u < 43
    · rw [if_pos hsmall]
      let code (a : ℕ) := Nat.log 2 (42*p a/N)
      suffices h : T.card ≤ (range 7).card by simpa using h
      apply card_le_card_of_injOn code
      · intro a ha
        have hle : 42*p a/N ≤ 42 := Nat.div_le_of_le_mul (by
          have := Nat.mul_le_mul_left 42 ((ple a (mem_filter.mp ha).1).trans (mem_Icc.mp (hS a (mem_filter.mp ha).1).1).2)
          omega)
        have hpos : 42*p a/N ≠ 0 := by
          have h := (hp a (mem_filter.mp ha).1).2.2.1
          exact Nat.ne_of_gt (Nat.div_pos h.le (by omega))
        have h := Nat.pow_log_le_self 2 hpos
        apply mem_range.mpr
        by_contra! bad
        have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
        change 2^7 ≤ 2^(Nat.log 2 (42*p a/N)) at this
        norm_num at this
        omega
      · intro x hx y hy hc
        have block {a c : ℕ} (ha : a ∈ T) (hc' : c ∈ T) (he : code a = code c) : p c ≤ 2*p a := by
          have hza : 42*p a/N ≠ 0 := Nat.ne_of_gt
            (Nat.div_pos (by have := (hp a (mem_filter.mp ha).1).2.2.1; omega) (by omega))
          have lo' := Nat.pow_log_le_self 2 hza
          have hi' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (42*p c/N)
          change 2^code a ≤ _ at lo'
          change _ < 2^(code c+1) at hi'
          rw [← he, pow_succ] at hi'
          have L' := (Nat.le_div_iff_mul_le (by omega : 0 < N)).mp lo'
          have H' := (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mp hi'
          nlinarith only [L',H']
        rcases lt_trichotomy (p x) (p y) with h | h | h
        · exact False.elim ((not_lt_of_ge (block hx hy hc)) (best hx hy h).1)
        · exact inj hx hy h
        · exact False.elim ((not_lt_of_ge (block hy hx hc.symm)) (best hy hx h).1)
    · rw [if_neg hsmall, add_zero]
      apply card_le_one.mpr
      intro x hx y hy
      have impossible {a c : ℕ} (ha : a ∈ T) (hc : c ∈ T) (h : p a < p c) : False := by
        have H := (best ha hc h).2
        have A : 42*(p a)^2 ≤ a^2 := by
          have J := Nat.mul_le_mul_right ((p a)^2) (show 43 ≤ u by omega)
          have K := (hp a (mem_filter.mp ha).1).1.two_le
          nlinarith only [eq' a ha,J,Nat.pow_le_pow_left K 2]
        have C : 42*(p c)^2 ≤ c^2 := by
          have J := Nat.mul_le_mul_right ((p c)^2) (show 43 ≤ u by omega)
          have K := (hp c (mem_filter.mp hc).1).1.two_le
          nlinarith only [eq' c hc,J,Nat.pow_le_pow_left K 2]
        have H' := Nat.pow_lt_pow_left H (by decide : 2 ≠ 0)
        have hN := (mem_Icc.mp (hS c (mem_filter.mp hc).1).1).2
        have hl := (hp a (mem_filter.mp ha).1).2.2.1
        have K := Nat.pow_lt_pow_left (hN.trans_lt hl) (by decide : 2 ≠ 0)
        nlinarith only [A,C,H',K]
      rcases lt_trichotomy (p x) (p y) with h | h | h
      · exact (impossible hx hy h).elim
      · exact inj hx hy h
      · exact (impossible hy hx h).elim
  have sub : S ⊆ D.biUnion (fun u => S.filter (fun a => d a = u)) :=
    fun a ha => mem_biUnion.mpr ⟨d a,Dmem a ha,mem_filter.mpr ⟨ha,rfl⟩⟩
  exact ((card_le_card sub).trans card_biUnion_le).trans
    ((sum_le_sum cap).trans (by decide +kernel))

private def oddPrimes : Finset ℕ := (Nat.primesLE 97).erase 2
private def mainPrimes : Finset ℕ := oddPrimes.erase 5
private def diagPrimes : Finset ℕ := oddPrimes.filter (fun p => 13 ≤ p ∧ p%4=1)

private theorem main_mem {p : ℕ} (h : p ∈ mainPrimes) :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≤ 97 := by
  simpa only [mainPrimes, oddPrimes, mem_erase, Nat.mem_primesLE, and_assoc, and_left_comm, and_comm] using h

private theorem odd_mem {p : ℕ} (h : p ∈ oddPrimes) : p.Prime ∧ p ≠ 2 ∧ p ≤ 97 := by
  simpa only [oddPrimes, mem_erase, Nat.mem_primesLE, and_assoc, and_left_comm, and_comm] using h

private theorem diag_mem {p : ℕ} (h : p ∈ diagPrimes) :
    p.Prime ∧ p ≠ 2 ∧ 13 ≤ p ∧ p%4=1 := by
  obtain ⟨hl, hh⟩ := mem_filter.mp h
  exact ⟨(odd_mem hl).1, (odd_mem hl).2.1, hh⟩

private theorem two_off_classes {S : Finset ℕ} {N b p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hI : S ⊆ Icc 1 N) (hc : ∀ a ∈ S, a%25=7 ∨ a%25=18) :
    (offPart S b p).card ≤ 2*(N/(25*(p*p))+1) := by
  let A := S.filter (fun a => a%25=7)
  let B := S.filter (fun a => a%25=18)
  have cut : offPart S b p ⊆ offPart A b p ∪ offPart B b p := by
    intro a ha
    obtain ⟨hs, hp⟩ := mem_filter.mp ha
    rcases hc a hs with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,h⟩,hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,h⟩,hp⟩)
  have hA := off_part_mod (b := b) hp hp5 (show A ⊆ Icc 1 N from fun _ ha => hI (mem_filter.mp ha).1)
    (fun _ ha => (mem_filter.mp ha).2)
  have hB := off_part_mod (b := b) hp hp5 (show B ⊆ Icc 1 N from fun _ ha => hI (mem_filter.mp ha).1)
    (fun _ ha => (mem_filter.mp ha).2)
  have hh := (card_le_card cut).trans (card_union_le _ _)
  have := Nat.div_le_div_right (c := 25*(p*p)) (Nat.sub_le N 1)
  omega

private theorem small_off_classes {N b : ℕ} (hn : 986747 ≤ N)
    (_hb : 0 < b) (S : Finset ℕ) (hI : S ⊆ Icc 1 N)
    (hc : ∀ a ∈ S, a%25=7 ∨ a%25=18)
    (hs : ∀ a ∈ S, ∃ p ∈ mainPrimes, p*p ∣ a*b+1) :
    25*scale*(S.card + ((support b).map saving).sum) ≤ 320858000*N + 25*scale*46 := by
  let Q := mainPrimes.filter (fun p => ¬ p ∣ b)
  have cover : S ⊆ Q.biUnion (offPart S b) := by
    intro a ha
    obtain ⟨p,hp,hd⟩ := hs a ha
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, fun h => square_no_dvd (main_mem hp).1 h hd⟩,
      mem_filter.mpr ⟨ha,hd⟩⟩
  have H := scaled_sieve (offPart S b) (25*scale) N (fun p => 2*weight 1 p) (fun _ => 2) cover
    (fun p hp => by
      have ⟨hpr, _, h5, _⟩ := main_mem (mem_filter.mp hp).1
      have HH := Nat.mul_le_mul_left (25*scale) (two_off_classes (b := b) hpr h5 hI hc)
      have hd := scale_div (l := N) (c := 25) (k := 1) hpr.pos (by decide)
      simp only [mul_one] at hd
      nlinarith only [HH,hd])
  let D := mainPrimes.filter (fun p => p ∣ b)
  have hD : ∀ p ∈ D, 25*scale*saving p ≤ N*(2*weight 1 p) := by
    intro p hp
    obtain ⟨hpr,_,h5,_⟩ := main_mem (mem_filter.mp hp).1
    have HD := scale_div (l := 2*986747) (c := 25) (k := 1) hpr.pos (by decide)
    simp only [mul_one] at HD
    rw [saving, if_neg h5, pow_two]
    exact HD.trans (by
      have T := Nat.mul_le_mul_right (2*weight 1 p) hn
      nlinarith only [T])
  have req : ∀ p ∈ (support b).toFinset, p ≠ 5 → p ∈ D := by
    intro p hp h5
    obtain ⟨h1,h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    have test : ∀ p ∈ smallQ, p ≠ 5 → p ∈ mainPrimes := by decide
    exact mem_filter.mpr ⟨test p h1 h5, of_decide_eq_true h2⟩
  have save : ((support b).map saving).sum ≤ ∑ p ∈ D, saving p := by
    rw [← List.sum_toFinset _ (support_nodup b)]
    let E := (support b).toFinset.filter (fun p => p ≠ 5)
    have he : ∑ p ∈ E, saving p = ∑ p ∈ (support b).toFinset, saving p := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : p = 5 <;> simp [h,saving]
    rw [← he]
    exact sum_le_sum_of_subset (fun p hp => req p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  have hsv : 25*scale*((support b).map saving).sum ≤ N*(∑ p ∈ D, (2*weight 1 p)) :=
    (Nat.mul_le_mul_left (25*scale) save).trans (by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact sum_le_sum hD)
  have hsum : ∑ p ∈ Q, (2*weight 1 p) + ∑ p ∈ D, (2*weight 1 p) ≤ 320858000 := by
    rw [show D = mainPrimes.filter (fun p => ¬ ¬ p∣b) by ext p; simp [D]]
    dsimp [Q]
    rw [Finset.sum_filter_add_sum_filter_not]
    decide +kernel
  have cnt : Q.card ≤ 23 := (card_le_card (filter_subset _ _)).trans (by decide)
  have Hs := Nat.mul_le_mul_left N hsum
  rw [Nat.mul_add] at Hs
  simp only [sum_const, smul_eq_mul] at H
  unfold scale at H hsv ⊢
  omega

private theorem medium_off {N b : ℕ} (hn : 986747 ≤ N) (hN : N ≤ 1792580)
    (S : Finset ℕ) (hI : S ⊆ Icc 1 N)
    (hS : ∀ a ∈ S, ∃ p, p.Prime ∧ 97 < p ∧ 32*p ≤ N ∧ p*p ∣ a*b+1) :
    scale*S.card ≤ 5320000*N := by
  let Q := (Nat.primesLE (N/32)).filter (fun p => 97 < p)
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 32*p ≤ N ∧ 97 < p := by
    have h := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact ⟨h.2, by omega, (mem_filter.mp hp).2⟩
  have sub : S ⊆ Q.biUnion (offPart S b) := by
    intro a ha
    obtain ⟨p,hp,hl,hk,hd⟩ := hS a ha
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,hl⟩,
      mem_filter.mpr ⟨ha,hd⟩⟩
  have H := scaled_sieve (offPart S b) scale N wOff (fun _ => 1) sub (fun p hp => by
    obtain ⟨hpr,_,h97⟩ := hQ p hp
    have h := card_interval (fun a ha => hI (mem_filter.mp ha).1) (fun _ ha _ hb =>
      off_modEq hpr (mem_filter.mp ha).2 (mem_filter.mp hb).2) (S := offPart S b p)
    have hh := Nat.div_le_div_right (c := p*p) (Nat.sub_le N 1)
    have hi := scale_div (l := N) (c := 1) (k := 1) hpr.pos (by decide)
    have h' := Nat.mul_le_mul_left scale (show (offPart S b p).card ≤ N/(p*p)+1 by omega)
    rw [wOff, if_pos h97]
    simp only [one_mul] at hi
    nlinarith only [h', hi])
  have hw := (global_weights Q (fun p hp => ⟨(hQ p hp).1, by have := (hQ p hp).2.1; omega⟩)).2.1
  have hw' := Nat.mul_le_mul_left N hw
  have hc := prime_count hn hN Q (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
  simp only [sum_const, smul_eq_mul, mul_one] at H
  unfold scale at H ⊢
  omega

private theorem parity_count {S : Finset ℕ} {N b q k : ℕ} (hbN : b ≤ N) (hq : 0 < q) (hk : 0 < k)
    (hu : ∀ a ∈ S, a ≤ N ∧ (a%2=1 ∨ b≤a))
    (hf : ∀ (T : Finset ℕ) (L e : ℕ), T ⊆ S → T ⊆ Icc L N →
      (∀ a ∈ T, a%2=e) → T.card ≤ k*((N-L)/(2*(q*q))+1)) :
    2*scale*S.card ≤ (2*N-b)*weight k q + 2*scale*(2*k) := by
  let A := S.filter (fun a => a%2=1)
  let B := S.filter (fun a => a%2=0)
  have hA := hf A 0 1 (filter_subset _ _) (fun a ha =>
    mem_Icc.mpr ⟨Nat.zero_le _,(hu a (mem_filter.mp ha).1).1⟩) (fun _ ha => (mem_filter.mp ha).2)
  have hB := hf B b 0 (filter_subset _ _) (fun a ha => by
    have ⟨hs, he⟩ := mem_filter.mp ha
    have H := hu a hs
    exact mem_Icc.mpr ⟨H.2.resolve_left (by omega),H.1⟩) (fun _ ha => (mem_filter.mp ha).2)
  have hcov : S ⊆ A ∪ B := by
    intro a ha
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
  have hs := (card_le_card hcov).trans (card_union_le A B)
  simp only [Nat.sub_zero] at hA
  have ha := Nat.mul_le_mul_left (2*scale) hA
  have hb := Nat.mul_le_mul_left (2*scale) hB
  have H := Nat.mul_le_mul_left (2*scale) hs
  have h1 := scale_div (l := N) (c := 2) hq hk
  have h2 := scale_div (l := N-b) (c := 2) hq hk
  have he : 2*N-b=N+(N-b) := by omega
  rw [he, add_mul]
  nlinarith only [H,ha,hb,h1,h2]

private theorem same_square {a b p : ℕ} (hp : p.Prime) (ha : p*p∣a*a+1) (hb : p*p∣a*b+1) :
    a ≡ b [MOD p*p] ∧ p*p ∣ b*b+1 := by
  have h := off_modEq hp ha (show p*p ∣ b*a+1 by simpa [Nat.mul_comm] using hb)
  exact ⟨h, Nat.modEq_zero_iff_dvd.mp (((h.mul h).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr ha))⟩

private theorem both_roots {b : ℕ} (h13 : 169∣b*b+1) (h17 : 289∣b*b+1) :
    b%48841=3141 ∨ b%48841=4662 ∨ b%48841=44179 ∨ b%48841=45700 := by
  have r13 : b%169=70 ∨ b%169=99 := by
    have h : ∀ x : Fin 169, (x.val*x.val+1)%169=0 → x.val=70 ∨ x.val=99 := by decide +kernel
    exact h ⟨_,Nat.mod_lt _ (by decide)⟩ ((mul_add_mod b b 169).symm.trans (Nat.mod_eq_zero_of_dvd h13))
  have r17 : b%289=38 ∨ b%289=251 := by
    have h : ∀ x : Fin 289, (x.val*x.val+1)%289=0 → x.val=38 ∨ x.val=251 := by decide +kernel
    exact h ⟨_,Nat.mod_lt _ (by decide)⟩ ((mul_add_mod b b 289).symm.trans (Nat.mod_eq_zero_of_dvd h17))
  have f (r : ℕ) (h : b%169=r%169) (h' : b%289=r%289) : b%48841=r%48841 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 169 289)).mp ⟨h,h'⟩
  rcases r13 with h | h <;> rcases r17 with j | j
  all_goals first
    | exact Or.inl (f 3141 h j)
    | exact Or.inr (Or.inl (f 4662 h j))
    | exact Or.inr (Or.inr (Or.inl (f 44179 h j)))
    | exact Or.inr (Or.inr (Or.inr (f 45700 h j)))

private theorem same_extra {b : ℕ} (hb : b ≤ 1792580) (h13 : 169∣b*b+1) (h17 : 289∣b*b+1)
    {p : ℕ} (hp : p ∈ diagPrimes) (hd : p*p∣b*b+1) : p=13 ∨ p=17 := by
  have test : ∀ i : Fin 37, ∀ r ∈ ([3141,4662,44179,45700] : List ℕ), ∀ p ∈ diagPrimes,
      p*p ∣ (i.val*48841+r)*(i.val*48841+r)+1 → p=13 ∨ p=17 := by decide +kernel
  let i : Fin 37 := ⟨b/48841,by omega⟩
  apply test i (b%48841) (by simpa using both_roots h13 h17) p hp
  have be : i.val*48841+b%48841=b := by
    dsimp [i]
    have := Nat.mod_add_div b 48841
    omega
  rwa [be]

private theorem same_weight {b : ℕ} (hb : b ≤ 1792580) :
    ∑ p ∈ diagPrimes.filter (fun p => p*p∣b*b+1), weight 1 p ≤ 9378000 := by
  let Q := diagPrimes.filter (fun p => p*p∣b*b+1)
  have test : ∀ s ∈ diagPrimes.powerset, (∏ p ∈ s, p) ≤ 1792580 →
      (13 ∈ s → 17 ∈ s → ∀ p ∈ s, p=13 ∨ p=17) →
      (∑ p ∈ s, weight 1 p) ≤ 9378000 := by decide +kernel
  apply test Q (mem_powerset.mpr (filter_subset _ _))
  · have hz : (∏ p ∈ Q, (p : ℤ)*(p : ℤ)) ∣ (b : ℤ)*(b : ℤ)+1 := by
      apply Finset.prod_dvd_of_coprime
      · intro p hp q hq hne
        have hpp := (diag_mem (mem_filter.mp hp).1).1
        have hqq := (diag_mem (mem_filter.mp hq).1).1
        have hc := ((Nat.coprime_primes hpp hqq).mpr hne).pow_left 2 |>.pow_right 2
        exact Nat.isCoprime_iff_coprime.mpr (by simpa [pow_two] using hc)
      · intro p hp
        exact_mod_cast (mem_filter.mp hp).2
    have dp : (∏ p ∈ Q, p*p) ∣ b*b+1 := by exact_mod_cast hz
    rw [Finset.prod_mul_distrib] at dp
    have h := Nat.le_of_dvd (by positivity : 0 < b*b+1) dp
    by_contra! hbig
    have J := Nat.mul_le_mul hbig hbig
    have K := Nat.mul_le_mul hb hb
    nlinarith only [h,J,K]
  · intro h13 h17 p hp
    exact same_extra hb (mem_filter.mp h13).2 (mem_filter.mp h17).2 (mem_filter.mp hp).1 (mem_filter.mp hp).2

private theorem same_head {N b : ℕ} (hbN : b ≤ N) (hb : b ≤ 1792580) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ≤ N ∧ (a%2=1 ∨ b≤a))
    (hd : ∀ a ∈ S, ∃ p ∈ diagPrimes, p*p∣a*a+1 ∧ p*p∣a*b+1) :
    2*scale*S.card ≤ (2*N-b)*9378000+2*scale*20 := by
  let Q := diagPrimes.filter (fun p => p*p∣b*b+1)
  let T (p : ℕ) := (diagPart S p).filter (fun a => p*p∣a*b+1)
  have sub : S ⊆ Q.biUnion T := by
    intro a ha
    obtain ⟨p,hp,hx,hy⟩ := hd a ha
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,(same_square (diag_mem hp).1 hx hy).2⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hx⟩,hy⟩⟩
  have H := scaled_sieve T (2*scale) (2*N-b) (weight 1) (fun _ => 2) sub (fun p hp => by
    have ⟨hp', hp₂,_,_⟩ := diag_mem (mem_filter.mp hp).1
    have he := (Nat.coprime_primes Nat.prime_two hp').mpr hp₂.symm
    exact parity_count hbN hp'.pos (by decide) (fun a ha => hS a (mem_filter.mp (mem_filter.mp ha).1).1)
      (fun F L e hF hI hpar => by
        simp only [one_mul]
        apply card_interval hI
        intro a ha c hc
        have get (a : ℕ) (ha : a ∈ F) :=
          same_square hp' (mem_filter.mp (mem_filter.mp (hF ha)).1).2 (mem_filter.mp (hF ha)).2
        have hn := (get a ha).1.trans (get c hc).1.symm
        exact (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 2 (p*p) by
          simpa [pow_two] using he.pow_right 2)).mp ⟨(hpar a ha).trans (hpar c hc).symm, hn⟩))
  have hW : (2*N-b)*(∑ p ∈ Q, weight 1 p) ≤ (2*N-b)*9378000 :=
    Nat.mul_le_mul_left (2*N-b) (same_weight hb)
  have hC : Q.card ≤ 10 := (card_le_card (filter_subset _ _)).trans (by decide)
  simp only [sum_const, smul_eq_mul] at H
  unfold scale at H ⊢
  omega

private theorem mixed_head {N b : ℕ} (hb : b ≤ N) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ≤ N ∧ (a%2=1 ∨ b≤a))
    (hd : ∀ a ∈ S, ∃ p ∈ oddPrimes, ∃ q ∈ diagPrimes, p ≠ q ∧ p*p∣a*b+1 ∧ q*q∣a*a+1) :
    2*scale*S.card ≤ (2*N-b)*5087000+2*scale*920 := by
  let Q (p : ℕ) := diagPrimes.filter (fun q => p ≠ q)
  let U (p : ℕ) := (Q p).biUnion (fun q => offPart (diagPart S q) b p)
  have sub : S ⊆ oddPrimes.biUnion U := by
    intro a ha
    obtain ⟨p, hp, q, hq, hne, hl, hr⟩ := hd a ha
    exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr
      ⟨q, mem_filter.mpr ⟨hq, hne⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨ha, hr⟩, hl⟩⟩⟩
  have H := scaled_sieve U (2*scale) (2*N-b)
    (fun p => ∑ q ∈ Q p, weight 2 (p*q)) (fun p => ∑ _q ∈ Q p, 4) sub (fun p hp => by
      obtain ⟨hpr, hp₂, _⟩ := odd_mem hp
      have c₁ := ((Nat.coprime_primes Nat.prime_two hpr).mpr hp₂.symm).pow_right 2
      exact scaled_sieve (fun q => offPart (diagPart S q) b p) (2*scale) (2*N-b)
        (fun q => weight 2 (p*q)) (fun _ => 4) Subset.rfl (fun q hq => by
          obtain ⟨hqd, hne⟩ := mem_filter.mp hq
          obtain ⟨hqr, hq₂, _⟩ := diag_mem hqd
          have c₂ := ((Nat.coprime_primes Nat.prime_two hqr).mpr hq₂.symm).pow_right 2
          have c₃ := (((Nat.coprime_primes hpr hqr).mpr hne).pow_left 2).pow_right 2
          exact parity_count hb (Nat.mul_pos hpr.pos hqr.pos) (by decide)
            (fun a ha => hS a (mem_filter.mp (mem_filter.mp ha).1).1) (fun F L e hF hI hpar => by
              have h := diag_classes (m := 2*(p*p)) hI hqr hq₂
                (by simpa [pow_two] using c₂.mul_left c₃)
                (fun a ha c hc => (Nat.modEq_and_modEq_iff_modEq_mul (by simpa [pow_two] using c₁)).mp
                  ⟨(hpar a ha).trans (hpar c hc).symm,
                    off_modEq hpr (mem_filter.mp (hF ha)).2 (mem_filter.mp (hF hc)).2⟩)
                (fun a ha => (mem_filter.mp (mem_filter.mp (hF ha)).1).2)
              simpa only [show 2*(p*p)*(q*q) = 2*((p*q)*(p*q)) by ring] using h)))
  have cert : (∑ p ∈ oddPrimes, ∑ q ∈ diagPrimes.filter (fun q => p ≠ q), weight 2 (p*q)) ≤ 5087000 ∧
      (∑ p ∈ oddPrimes, (diagPrimes.filter (fun q => p ≠ q)).card) ≤ 230 := by decide +kernel
  have hw : (2*N-b)*(∑ p ∈ oddPrimes, ∑ q ∈ Q p, weight 2 (p*q)) ≤ (2*N-b)*5087000 :=
    Nat.mul_le_mul_left (2*N-b) cert.1
  have hcnt : (∑ p ∈ oddPrimes, ∑ _q ∈ Q p, 4) ≤ 920 := by
    simp only [sum_const, smul_eq_mul, Q, ← Finset.sum_mul]
    omega
  have hc := Nat.mul_le_mul_left (2*scale) hcnt
  unfold scale at H hc ⊢
  omega

private theorem caseII {N b : ℕ} (hn : 986747 ≤ N) (hN : N ≤ 1792580)
    (hb : 0 < b) (hbN : b ≤ N) (hbs : b%25≠7 ∧ b%25≠18) (hbe : b%2=0) :
    ((Icc 1 N).filter (fun a => (a%25=7 ∨ a%25=18) ∧ ¬ Squarefree (a*b+1))).card +
    ((Icc 1 N).filter (fun a => (a%2=1 ∨ b≤a) ∧ (a%25≠7 ∧ a%25≠18) ∧
      ¬ Squarefree (a*a+1) ∧ ¬ Squarefree (a*b+1))).card ≤ (N+18)/25 := by
  classical
  let A := (Icc 1 N).filter (fun a => (a%25=7 ∨ a%25=18) ∧ ¬ Squarefree (a*b+1))
  let B := (Icc 1 N).filter (fun a => (a%2=1 ∨ b≤a) ∧ (a%25≠7 ∧ a%25≠18) ∧
      ¬ Squarefree (a*a+1) ∧ ¬ Squarefree (a*b+1))
  let S := A ∪ B
  let L := S.filter (fun a => ∃ p, p.Prime ∧ N < 32*p ∧ p*p ∣ a*b+1)
  let M := S.filter (fun a => ∃ p, p.Prime ∧ 97 < p ∧ 32*p ≤ N ∧ p*p ∣ a*b+1)
  let X := A.filter (fun a => ∃ p ∈ mainPrimes, p*p ∣ a*b+1)
  let D := B.filter (fun a => ∃ p, p.Prime ∧ p%4=1 ∧ 97 < p ∧ 42*p ≤ N ∧ p*p∣a*a+1)
  let E := B.filter (fun a => ∃ p, p.Prime ∧ p%4=1 ∧ N < 42*p ∧ p*p∣a*a+1)
  let G := B.filter (fun a => ∃ p ∈ diagPrimes, p*p∣a*a+1 ∧ p*p∣a*b+1)
  let P := B.filter (fun a => ∃ p ∈ oddPrimes, ∃ q ∈ diagPrimes, p ≠ q ∧ p*p∣a*b+1 ∧ q*q∣a*a+1)
  have incl (a : ℕ) (ha : a ∈ S) : a ∈ Icc 1 N :=
    (mem_union.mp ha).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
  have star (a : ℕ) (ha : a ∈ B) : a ≤ N ∧ (a%2=1 ∨ b≤a) :=
    ⟨(mem_Icc.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2.1⟩
  have two : 2∣b := Nat.dvd_of_mod_eq_zero hbe
  have disj : Disjoint A B := disjoint_left.mpr (fun a ha hb =>
    ((mem_filter.mp ha).2.1).elim (mem_filter.mp hb).2.2.1.1 (mem_filter.mp hb).2.2.1.2)
  have cover : S ⊆ (((((L ∪ M) ∪ X) ∪ D) ∪ E) ∪ G) ∪ P := by
    intro a ha
    have hsq : ¬ Squarefree (a*b+1) := (mem_union.mp ha).elim
      (fun h => (mem_filter.mp h).2.2) (fun h => (mem_filter.mp h).2.2.2.2)
    obtain ⟨p,hp,hdiv⟩ := square_witness hsq
    have hp₂ : p ≠ 2 := fun h => square_no_dvd hp (h ▸ two) hdiv
    by_cases hL : N < 32*p
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,p,hp,hL,hdiv⟩))))))
    by_cases hM : 97 < p
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,p,hp,hM,by omega,hdiv⟩))))))
    have hpo : p ∈ oddPrimes := mem_erase.mpr ⟨hp₂,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
    rcases mem_union.mp ha with haA | haB
    · have hp₅ : p ≠ 5 := fun h => star_mod (mem_filter.mp haA).2.1 hbs (by simpa [h] using hdiv)
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨haA,p,mem_erase.mpr ⟨hp₅,hpo⟩,hdiv⟩)))))
    · obtain ⟨q,hq,hdivq⟩ := square_witness (mem_filter.mp haB).2.2.2.1
      obtain ⟨h4,h13⟩ := diag_prime (mem_filter.mp haB).2.2.1 hq hdivq
      by_cases hE : N < 42*q
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨haB,q,hq,h4,hE,hdivq⟩)))
      by_cases hD : 97 < q
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨haB,q,hq,h4,hD,by omega,hdivq⟩))))
      have hqd : q ∈ diagPrimes := mem_filter.mpr
        ⟨mem_erase.mpr ⟨by omega,Nat.mem_primesLE.mpr ⟨by omega,hq⟩⟩,h13,h4⟩
      by_cases h : p = q
      · subst p
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨haB,q,hqd,hdivq,hdiv⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨haB, p, hpo, q, hqd, h, hdiv, hdivq⟩)
  have hL := large_off (cross := false) hn hN hb hbN (by simp) (fun _ => two) L
    (fun a ha => ⟨(mem_Icc.mp (incl a (mem_filter.mp ha).1)).2,(mem_filter.mp ha).2⟩) (by simp)
  have hM := medium_off hn hN M (fun a ha => incl a (mem_filter.mp ha).1) (fun _ ha => (mem_filter.mp ha).2)
  have hX := small_off_classes (b := b) hn hb X (fun a ha => (mem_filter.mp (mem_filter.mp ha).1).1)
    (fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).2.1) (fun _ ha => (mem_filter.mp ha).2)
  have hD := medium_diag hn hN D (fun a ha => (mem_filter.mp (mem_filter.mp ha).1).1)
    (fun _ ha => (mem_filter.mp ha).2)
  have hE := large_diag hn E (fun a ha => ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
  have hG := same_head hbN (hbN.trans hN) G (fun a ha => star a (mem_filter.mp ha).1)
    (fun _ ha => (mem_filter.mp ha).2)
  have hP := mixed_head hbN P (fun a ha => star a (mem_filter.mp ha).1) (fun _ ha => (mem_filter.mp ha).2)
  have total : A.card+B.card ≤ L.card+M.card+X.card+D.card+E.card+G.card+P.card := by
    rw [← card_union_of_disjoint disj]
    have h := card_le_card cover
    have c1 := card_union_le L M
    have c2 := card_union_le (L∪M) X
    have c3 := card_union_le (L∪M∪X) D
    have c4 := card_union_le (L∪M∪X∪D) E
    have c5 := card_union_le (L∪M∪X∪D∪E) G
    have c6 := card_union_le (L∪M∪X∪D∪E∪G) P
    change S.card ≤ _
    omega
  change A.card+B.card ≤ _
  simp only [tailAllowance, Bool.false_eq_true, ↓reduceIte] at hL
  unfold scale at hM hX hD hG hP
  omega

end Erdos848H1

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R3_H2_R1_H1_R1.H1 := by
  intro N hNmin hNmax
  constructor
  · intro b b' hb₀ hbN _ hb₇ hb'₀ hb'N _ hb'₁₈
    exact Erdos848H1.caseIb hNmin hNmax hb₀ hbN hb₇ hb'₀ hb'N hb'₁₈
  · intro b hb₀ hbN _ hbStar hbEven
    exact Erdos848H1.caseII hNmin hNmax hb₀ hbN hbStar hbEven
