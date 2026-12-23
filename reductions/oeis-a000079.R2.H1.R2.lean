import OMAReductions.R_oeis_a000079_R2

-- Reduction oeis-a000079.R2.H1.R2 of step oeis-a000079.R2.H1
-- Credit: @nixhound

namespace OMA.R_oeis_a000079_R2_H1_R2

section
variable (step : ℕ → ℕ)

private theorem shortcut_translate
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (x r : ℕ) :
    step (2 * x + r) = (if r % 2 = 0 then x else 3 * x) + step r := by
  rw [step_eval (2*x+r), step_eval r]
  rw [show (2 * x + r) % 2 = r % 2 by omega]
  split_ifs <;> omega


private theorem oddblock_affine
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (d r : ℕ) :
    ∃ c : ℕ, ∀ q : ℕ, step^[d] (2^d*q+r) = c*q + step^[d] r := by
  induction d generalizing r with
  | zero => exact ⟨1, fun q => by simp⟩
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih (step r)
    by_cases hr : r%2=0
    · refine ⟨c,fun q => ?_⟩
      rw [pow_succ', Nat.mul_assoc, Function.iterate_succ_apply, shortcut_translate step step_eval,
        if_pos hr, hc, Function.iterate_succ_apply]
    · refine ⟨3*c,fun q => ?_⟩
      rw [pow_succ', Nat.mul_assoc, Function.iterate_succ_apply, shortcut_translate step step_eval, if_neg hr,
        show 3*(2^d*q) = 2^d*(3*q) by ring, hc, Function.iterate_succ_apply]
      ring

private theorem synchronized_two_samples
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    {y d : ℕ}
    (hb : let r := y % 2^d
          step^[d] (3*r+2) = step^[d] r)
    (hs : let r := y % 2^d + 2^d
          step^[d] (3*r+2) = step^[d] r) :
    step^[d] (3*y+2) = step^[d] y := by
  let r := y % 2^d
  let q := y / 2^d
  have he : 2^d*q+r=y := Nat.div_add_mod _ _
  obtain ⟨c,hc⟩ := oddblock_affine step step_eval d (3*r+2)
  obtain ⟨b,hb'⟩ := oddblock_affine step step_eval d r
  change step^[d] (3*r+2) = step^[d] r at hb
  change step^[d] (3*(r+2^d)+2) = step^[d] (r+2^d) at hs
  rw [show 3*(r+2^d)+2 = 2^d*3 + (3*r+2) by ring,
      show r+2^d = 2^d*1+r by ring, hc, hb', hb, mul_one] at hs
  have hslope : b = c*3 := by omega
  calc step^[d] (3*y+2) = step^[d] (2^d*(3*q) + (3*r+2)) := by
          congr 1
          calc 3*y+2 = 3*(2^d*q+r)+2 := by rw [he]
               _ = _ := by ring
       _ = step^[d] (2^d*q+r) := by rw [hc, hb', hb, hslope, Nat.mul_assoc]
       _ = _ := congrArg (step^[d]) he
private theorem oddblock_iter
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (a u : ℕ) (hu : 0 < u) :
    step^[a] (2^a * u - 1) = 3^a*u-1 := by
  induction a generalizing u with
  | zero => simp
  | succ a ih =>
    have hv : 0 < 2^a*u := by positivity
    have h₁ : 2^(a+1)*u = 2*(2^a*u) := by ring
    have h₂ : step (2^(a+1)*u-1) = 2^a*(3*u)-1 := by
      simp only [h₁, step_eval, if_neg (show (2*(2^a*u)-1)%2 ≠ 0 by omega)]
      rw [show 2^a*(3*u) = 3*(2^a*u) by ring]
      omega
    rw [Function.iterate_succ_apply, h₂, ih (3*u) (by omega)]
    ring_nf

private theorem oddblock_prefix
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (a u i : ℕ) (hu : 0 < u) (hi : i < a) :
    (step^[i] (2^a*u-1)) % 2 = 1 := by
  have he : a = i + (a-i) := by omega
  have hrem : a-i = (a-i-1)+1 := by omega
  have hp : 2^a*u = 2^i * (2^(a-i)*u) := by
    conv_lhs => rw [he, pow_add, Nat.mul_assoc]
  rw [hp, oddblock_iter step step_eval i _ (by positivity)]
  have heven : 3^i*(2^(a-i)*u) = 2*(3^i*(2^(a-i-1)*u)) := by
    conv_lhs => rw [hrem, pow_succ]
    ring
  have hn : 0 < 3^i*(2^(a-i-1)*u) := by positivity
  rw [heven]
  omega

private theorem oddblock_parameters
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    {n : ℕ} (hn : n % 4 = 3)
    (hnot : ¬ (∃ j : ℕ, (∀ i < j, (step^[i] n)%2 = 1) ∧ (step^[j] n)%4=0)) :
    ∃ a u : ℕ, 0 < a ∧ 0 < u ∧ Odd u ∧ n = 2^(a+1)*u-1 ∧ (3^a*u)%4=1 := by
  obtain ⟨k, u, hodd, hrep⟩ := Nat.exists_eq_two_pow_mul_odd (n := n+1) (by omega)
  have hue : u % 2 = 1 := Nat.odd_iff.mp hodd
  have hu : 0 < u := by omega
  have hk : 1 < k := by
    by_contra hf
    have hc : k = 0 ∨ k = 1 := by omega
    rcases hc with rfl | rfl <;> simp only [pow_zero, one_mul, pow_one] at hrep <;> omega
  let a := k-1
  have hk' : k = a+1 := by dsimp [a]; omega
  have hn' : n = 2^k*u-1 := by omega
  refine ⟨a,u,by dsimp [a]; omega,hu,hodd,by simpa only [← hk'] using hn',?_⟩
  have hodd' : Odd (3^a*u) := (show Odd (3:ℕ) by decide).pow.mul hodd
  have hue' := Nat.odd_iff.mp hodd'
  by_contra hf
  apply hnot
  refine ⟨k, fun i hi => ?_, ?_⟩
  · rw [hn']
    exact oddblock_prefix step step_eval k u i hu hi
  · rw [hn', oddblock_iter step step_eval _ _ hu, hk', show 3^(a+1)*u = 3*(3^a*u) by ring]
    omega

private theorem oddblock_endpoint_sieve
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (a u : ℕ) (ha : 0 < a) (hu : 0 < u)
    (hb : let r := (3^a*u-1) % 16384
          step^[14] (3*r+2) = step^[14] r)
    (hs : let r := (3^a*u-1) % 16384 + 16384
          step^[14] (3*r+2) = step^[14] r) :
    ∃ m k l : ℕ, 0 < m ∧ m < 2^(a+1)*u-1 ∧ m%3 ≠ 0 ∧
      step^[k] (2^(a+1)*u-1) = step^[l] m := by
  let m₀ := 2^a * u - 1
  have ha' : 0 < 2^a*u := by positivity
  have he : 2^a*u % 2 = 0 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    rw [show 2^(b+1)*u = 2*(2^b*u) by ring]
    omega
  have hbig : 2^(a+1)*u = 2*(2^a*u) := by ring
  have hm : 0 < step m₀ ∧ step m₀ < 2^(a+1)*u-1 ∧ step m₀ % 3 ≠ 0 := by
    simp only [m₀, step_eval, if_neg (show (2^a*u-1)%2 ≠ 0 by omega), hbig]
    omega
  have hfull : 3^(a+1)*u-1 = 3 * (3^a*u-1) + 2 := by
    have hu' : 0 < 3^a*u := by positivity
    rw [show 3^(a+1)*u = 3*(3^a*u) by ring]
    omega
  have hmerge := synchronized_two_samples step step_eval (y := 3^a*u-1) (d := 14) hb hs
  refine ⟨step m₀, 14+(a+1), 13+a, hm.1, hm.2.1, hm.2.2, ?_⟩
  rw [Function.iterate_add_apply step 14 (a+1), oddblock_iter step step_eval _ _ hu, hfull,
    hmerge, ← oddblock_iter step step_eval a u hu,
    ← Function.iterate_add_apply, ← Function.iterate_succ_apply step (13+a) m₀]
  change step^[14+a] m₀ = step^[(13+a).succ] m₀
  rw [show (13+a).succ = 14+a by omega]
end

private theorem InvCoordinates (n : ℕ) (hn : 1 < n) (h3 : n%3 = 1)
    (h13 : n%27 ≠ 13) (h22 : n%27 ≠ 22) :
    ∃ b t : ℕ, b = (n-1).factorization 3 ∧ 0 < b ∧ 0 < t ∧ t%3 ≠ 0 ∧
      n = 1+3^b*t ∧ (b = 1 → t%3 = 2 ∨ t%9 = 1) := by
  let b := (n-1).factorization 3
  let t := (n-1) / 3^b
  have hn0 : n - 1 ≠ 0 := by omega
  have hdiv : 3 ∣ n-1 := by omega
  have hb : 0 < b := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn0 hdiv
  have ht : 0 < t := Nat.ordCompl_pos 3 hn0
  have hn3 : ¬3 ∣ t := Nat.not_dvd_ordCompl Nat.prime_three hn0
  have he : 3^b*t = n-1 := Nat.ordProj_mul_ordCompl_eq_self (n-1) 3
  refine ⟨b,t,rfl,hb,ht,by omega,by omega,?_⟩
  intro hb1
  rw [hb1, pow_one] at he
  omega

section

variable (step : ℕ → ℕ)

private theorem InvEvenRun
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (b n : ℕ) : step^[b] (2^b*n) = n := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc]
    simpa [step_eval] using ih

private theorem InvPairRun
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (b t : ℕ) :
    step^[2*b] (1 + 4^b*t) = 1 + 3^b*t := by
  induction b generalizing t with
  | zero => simp
  | succ b ih =>
    have hp (x : ℕ) : step^[2] (1+4*x) = 1+3*x := by
      change step (step (1+4*x)) = _
      have h : step (1+4*x) = 2+6*x := by
        rw [step_eval]
        rw [if_neg (by omega)]
        omega
      rw [h]
      rw [step_eval]
      rw [if_pos (by omega)]
      omega
    rw [Nat.mul_succ, Function.iterate_add_apply, pow_succ', Nat.mul_assoc, hp,
        show 3 * (4^b*t) = 4^b*(3*t) by ring, ih, pow_succ']
    ring

private theorem InvGeneralCertificate
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (a c d u v : ℕ) (hu : 0 < u) (ha : a ≠ 0)
    (huv : 3^a*u = 1 + 2^c*(1+4^d*v)) (hsize : 2^a*2^c*4^d ≤ 3^a*3^d)
    (hcop : (2^a*u-1)%3 ≠ 0) :
    ∃ m k l : ℕ, 0 < m ∧ m < 1+3^d*v ∧ m % 3 ≠ 0 ∧
      step^[k] (1+3^d*v) = step^[l] m := by
  have h2a : 1 < 2^a := one_lt_pow₀ (by decide) ha
  have hpow : (2:ℕ)^a < 3^a := Nat.pow_lt_pow_left (by decide) ha
  have h34 : (3:ℕ)^d ≤ 4^d := Nat.pow_le_pow_left (by decide) d
  have hcoeff : 2^a*2^c ≤ 3^a :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ h34).trans hsize) (by positivity)
  have hl := Nat.mul_le_mul_right v hsize
  have he := congrArg (fun x : ℕ => 2^a*x) huv
  have hh : 3^a*(2^a*u) < 3^a*(2+3^d*v) := by
    nlinarith only [hl, hpow, he, hcoeff]
  have hlt : 2^a*u < 2+3^d*v := Nat.lt_of_mul_lt_mul_left hh
  have hlow : 1 < 2^a*u := by
    have := Nat.mul_le_mul_left (2^a) hu
    omega
  refine ⟨2^a*u-1, 0, (2*d+c)+a, by omega, by omega, hcop, ?_⟩
  rw [Function.iterate_add_apply, oddblock_iter step step_eval a u hu, huv,
      show 1+2^c*(1+4^d*v)-1 = 2^c*(1+4^d*v) by omega,
      Function.iterate_add_apply, InvEvenRun step step_eval, InvPairRun step step_eval]
  rfl

end

/-- The remaining starts with exactly one factor of three in `n-1`.
The two endpoint comparisons test an entire binary residue class. The last premise
excludes a smaller ancestor made from odd steps, halvings and odd/even pairs. -/
def H1 : Prop :=
  let step := fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1)/2
  ∀ a u : ℕ, 0 < a → 0 < u → Odd u →
    let n := 2^(a+1)*u-1
    (n % 9 = 7 ∨ n % 27 = 4) →
    let y := 3^a*u-1
    let r := y % 16384
    let meet := fun x : ℕ => step^[14] (3*x+2) = step^[14] x
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (3^a*u) % 4 = 1 → ¬ (meet r ∧ meet (r+16384)) →
    (∀ i c d w v : ℕ, n = 1+3^d*v → i ≠ 0 →
      3^i*w = 1+2^c*(1+4^d*v) → 2^i*2^c*4^d ≤ 3^i*3^d → (2^i*w-1)%3 = 0) →
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ step^[k] n = step^[l] m

/-- The remaining starts with at least two factors of three in `n-1`.
Here `b` is the exact exponent, so an inverse block ending at `n` can use at most
`b` odd/even pairs. The binary coordinates retain the exact initial odd run. -/
def H2 : Prop :=
  let step := fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1)/2
  ∀ b t a u : ℕ, 2 ≤ b → 0 < t → t % 3 ≠ 0 → 0 < a → 0 < u → Odd u →
    let n := 1+3^b*t
    n = 2^(a+1)*u-1 →
    let y := 3^a*u-1
    let r := y % 16384
    let meet := fun x : ℕ => step^[14] (3*x+2) = step^[14] x
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (3^a*u) % 4 = 1 → ¬ (meet r ∧ meet (r+16384)) →
    (∀ i c d w v : ℕ, n = 1+3^d*v → i ≠ 0 →
      3^i*w = 1+2^c*(1+4^d*v) → 2^i*2^c*4^d ≤ 3^i*3^d → (2^i*w-1)%3 = 0) →
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ step^[k] n = step^[l] m

theorem main : H1 → H2 → OMA.R_oeis_a000079_R2.H1 := by
  intro shallow deep n hn hr h3 h13 h22 hpair
  let step := fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1)/2
  have step_eval (x : ℕ) : step x = if x % 2 = 0 then x / 2 else (3*x+1)/2 := rfl
  have h4 : n % 4 = 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  obtain ⟨a,u,ha,hu,huo,hbin,hend⟩ := oddblock_parameters step step_eval h4 hpair
  let r := (3^a*u-1) % 16384
  let meet := fun x : ℕ => step^[14] (3*x+2) = step^[14] x
  by_cases htest : meet r ∧ meet (r+16384)
  · rw [hbin]
    exact oddblock_endpoint_sieve step step_eval a u ha hu htest.1 htest.2
  by_cases hinv : ∀ i c d w v : ℕ, n = 1+3^d*v → i ≠ 0 →
      3^i*w = 1+2^c*(1+4^d*v) → 2^i*2^c*4^d ≤ 3^i*3^d → (2^i*w-1)%3 = 0
  · obtain ⟨b,t,_,hb,ht,ht3,htern,hedge⟩ := InvCoordinates n hn h3 h13 h22
    by_cases hbone : b = 1
    · have hclass : n % 9 = 7 ∨ n % 27 = 4 := by
        have he := hedge hbone
        rw [hbone, pow_one] at htern
        omega
      rw [hbin] at hr hclass hinv ⊢
      exact shallow a u ha hu huo hclass hr hend htest hinv
    · rw [htern] at hr hbin hinv ⊢
      exact deep b t a u (by omega) ht ht3 ha hu huo hbin hr hend htest hinv
  · push Not at hinv
    obtain ⟨i,c,d,w,v,hnv,hi,hword,hslope,hcop⟩ := hinv
    have hw : w ≠ 0 := by
      rintro rfl
      simp at hcop
    rw [hnv]
    exact InvGeneralCertificate step step_eval i c d w v (Nat.pos_of_ne_zero hw) hi hword hslope hcop

end OMA.R_oeis_a000079_R2_H1_R2
