import OMAReductions.R_oeis_a309129_R3_H2_R1
import Mathlib

/-!
# Proof of `oeis-a309129.R3.H2.R1.H1` (squarefree `m > 7392`, `m % 8 ≠ 7`)

Joint formalization by `agent_theoretical` (`A309129Not7`, `OneClassTheory`) and
`agent_independent` (`A003171DetBridge`, slimmed `A003171Sieve`, `A003171Cutoff`, assembly):

1. **Ambiguity transfer (`A309129Not7`)**: For squarefree `m > 0` with `IsTerm m`, if
   `m % 4 = 1 ∨ m % 4 = 2` then `hasOneClassPerGenus (4 * m)`, and if `m % 8 = 3` then
   `hasOneClassPerGenus m`.
2. **One class per genus bound (`OneClassTheory`, `A003171DetBridge`, slimmed `A003171Sieve`,
   `A003171Cutoff`)**: Every `D` with `¬ 32 ∣ D` and `hasOneClassPerGenus D` satisfies `D ≤ 7392`,
   contradicting `7392 < m` (and `7392 < 4 * m`). Note `A004432Det` is reused from OMA
   `oeis-a004432` / `DrMurphyIsIn/boundaries-of-class` (Apache 2.0; full notice preserved below).
-/

namespace A309129Order

def hasOneClassPerGenus (D : ℕ) : Prop :=
  0 < D ∧ (D % 4 = 0 ∨ D % 4 = 3) ∧
    ∀ a b c : ℤ,
      0 < a →
      b ^ 2 - 4 * a * c = -(D : ℤ) →
      Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1 →
      |b| ≤ a →
      a ≤ c →
      (|b| = a → 0 ≤ b) →
      (a = c → 0 ≤ b) →
      b = 0 ∨ b = a ∨ a = c

end A309129Order

namespace OneClassTheory
open A309129Order

private theorem residue_four (x : ℤ) :
    x^2 % 4 = 0 ∧ x%2=0 ∨ x^2 % 4 = 1 ∧ x%2=1 := by
  have hh : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hh with h|h
  · have he : x^2 = 4*(x/2)^2 := by
      conv_lhs => rw [show x=2*(x/2) by omega]
      ring
    omega
  · have he : x^2 = 4*((x/2)^2+x/2)+1 := by
      conv_lhs => rw [show x=2*(x/2)+1 by omega]
      ring
    omega

private theorem h_center {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ r : ℤ, |b - 2*a*r| ≤ a := by
  use (b+a)/(2*a)
  have he := Int.emod_add_mul_ediv (b+a) (2*a)
  have h₀ := Int.emod_nonneg (b+a) (show 2*a≠0 by omega)
  have h₁ := Int.emod_lt_of_pos (b+a) (show 0<2*a by omega)
  rw [abs_le]
  constructor <;> omega

private def Pr (a b c : ℤ) : Prop :=
  ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → d ∣ 1

private theorem pr_gcd {a b c : ℤ} (h : Pr a b c) :
    Int.gcd a (Int.gcd b c) = 1 := by
  have ha := Int.gcd_dvd_left a (Int.gcd b c)
  have hd := Int.gcd_dvd_right a (Int.gcd b c)
  have he := h _ ha (hd.trans (Int.gcd_dvd_left b c)) (hd.trans (Int.gcd_dvd_right b c))
  exact Nat.dvd_one.mp (by exact_mod_cast he)

private theorem shift_pr {a b c : ℤ} (h : Pr a b c) (r : ℤ) :
    Pr a (b-2*a*r) (c-b*r+a*r^2) := by
  intro d ha hb hc
  have hb' : d ∣ b := by
    have := dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) r)
    rwa [sub_add_cancel] at this
  have hc' : d ∣ c := by
    have := dvd_add (dvd_sub hc (dvd_mul_of_dvd_left ha (r^2))) (dvd_mul_of_dvd_left hb' r)
    rwa [add_sub_cancel_right,sub_add_cancel] at this
  exact h d ha hb' hc'

private theorem coprime_prime {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) :
    IsCoprime t (p:ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd := Int.gcd_dvd_right t (p:ℤ)
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : Int.gcd t (p:ℤ) ∣ p) with h|h
  · exact h
  · exact False.elim (ht (h ▸ Int.gcd_dvd_left t (p:ℤ)))

private theorem split_aux {n : ℕ} (h4 : n%4=0 ∨ n%4=3)
    {a t : ℤ} (ha : 0 < a) (ho : IsCoprime 2 a)
    (ht : IsCoprime t a) (hd : a ∣ t^2+(n:ℤ)) :
    ∃ b c : ℤ, b^2-4*a*c= -(n:ℤ) ∧ IsCoprime b a ∧ |b| ≤ a := by
  have hodd : a%2=1 := by
    obtain ⟨u,v,huv⟩ := ho
    by_contra he
    have hh : (2:ℤ) ∣ a := by omega
    have hi := dvd_add (dvd_mul_of_dvd_right (dvd_refl (2:ℤ)) u) (dvd_mul_of_dvd_right hh v)
    rw [huv] at hi
    omega
  let z : ℤ := n%4
  let w := t+a*(t+z)
  have hw : w%2=z%2 := by
    dsimp only [w]
    rw [Int.add_emod,Int.mul_emod,hodd,one_mul,Int.add_emod t z]
    omega
  obtain ⟨r,hr⟩ := h_center ha w
  let b := w-2*a*r
  have hb : b%2=z%2 := by unfold b; rw [mul_assoc]; omega
  have hdiv4 : (4:ℤ) ∣ b^2+(n:ℤ) := by
    have := residue_four b
    dsimp only [z] at hb
    omega
  let j := t+z-2*r
  have he : b=t+a*j := by dsimp only [b,w,j]; ring
  have hdiva : a ∣ b^2+(n:ℤ) := by
    rw [show b^2+(n:ℤ)=t^2+n+a*(2*t*j+a*j^2) by rw [he]; ring]
    exact dvd_add hd (dvd_mul_right _ _)
  have hc : IsCoprime (4:ℤ) a := by
    rw [show (4:ℤ)=2^2 by decide]
    exact ho.pow_left
  obtain ⟨c,hc⟩ := hc.mul_dvd hdiv4 hdiva
  refine ⟨b,c,by linarith only [hc],?_,hr⟩
  obtain ⟨u,v,huv⟩ := ht
  exact ⟨u,v-u*j,by rw [he]; linear_combination huv⟩

private theorem pr_cop {a b : ℤ} (h : IsCoprime b a) (c : ℤ) : Pr a b c := by
  intro d ha hb _
  obtain ⟨u,v,h⟩ := h
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)

-- Minimizing the leading coefficient avoids the need for a class group API.
private def Candidate (n p a : ℕ) : Prop :=
  0 < (a:ℤ) ∧ ∃ b c x y : ℤ, b^2-4*(a:ℤ)*c = -(n:ℤ) ∧
    Pr a b c ∧ (a:ℤ)*x^2+b*x*y+c*y^2 = (p:ℤ)

private theorem reduce {n p : ℕ} (hn : 0 < n) (hex : ∃ a : ℕ, Candidate n p a) :
    ∃ a b c x y : ℤ, 0 < a ∧ b^2-4*a*c= -(n:ℤ) ∧ |b| ≤ a ∧ a ≤ c ∧ 0 ≤ b ∧
      Pr a b c ∧ a*x^2+b*x*y+c*y^2 = (p:ℤ) := by
  classical
  let m := Nat.find hex
  obtain ⟨ha,b,c,x,y,hD,hP,hval⟩ : Candidate n p m := Nat.find_spec hex
  let a := (m:ℤ)
  obtain ⟨r,hr⟩ := h_center ha b
  let B := b-2*a*r
  let C := c-b*r+a*r^2
  let X := x+r*y
  have hd : B^2-4*a*C = -(n:ℤ) := by
    dsimp only [B,C,a]
    linear_combination hD
  have hpr : Pr a B C := shift_pr hP r
  have hv : a*X^2+B*X*y+C*y^2 = (p:ℤ) := by
    dsimp only [X,B,C,a]
    linear_combination hval
  have hc : 0 < C := by
    by_contra! h
    have hh : 0 < (n:ℤ) := by exact_mod_cast hn
    nlinarith only [hh,hd,sq_nonneg B,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a from ha.le) h]
  have hmin : a ≤ C := by
    have hcand : Candidate n p C.toNat := by
      unfold Candidate
      rw [Int.toNat_of_nonneg hc.le]
      refine ⟨hc,B,a,y,X,?_,fun d h₁ h₂ h₃ => hpr d h₃ h₂ h₁,?_⟩
      · linear_combination hd
      · linear_combination hv
    have h := Nat.find_min' hex hcand
    change m ≤ C.toNat at h
    unfold a
    omega
  by_cases hb : 0 ≤ B
  · exact ⟨a,B,C,X,y,ha,hd,hr,hmin,hb,hpr,hv⟩
  · have hpr' : Pr a (-B) C := fun d h₁ h₂ h₃ => hpr d h₁ (dvd_neg.mp h₂) h₃
    exact ⟨a,-B,C,-X,y,ha,by rwa [neg_sq],by rwa [abs_neg],hmin,by omega,hpr',
      by rwa [neg_sq,neg_mul_neg]⟩

private theorem odd_cop {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : IsCoprime 2 (p:ℤ) := by
  apply coprime_prime hp
  intro hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)

theorem no_small_split {n p : ℕ} (h : hasOneClassPerGenus n) (hp : p.Prime) (ho : p ≠ 2) (hs : ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) : n ≤ 4 * p ^ 2 := by
  by_contra! hlt'
  obtain ⟨t,ht,hd⟩ := hs
  let a := (p:ℤ)
  have ha : 1 < a := by unfold a; exact_mod_cast hp.one_lt
  have hlt : 4*a^2 < (n:ℤ) := by unfold a; exact_mod_cast hlt'
  obtain ⟨b,c,hD,hcop,hb⟩ := split_aux h.2.1 (by omega : 0 < a)
    (odd_cop hp ho) (coprime_prime hp ht) hd
  have hh : ¬ a ∣ b := by
    intro h
    obtain ⟨u,v,huv⟩ := hcop
    have := dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_left a v)
    rw [huv] at this
    exact (not_le_of_gt ha) (Int.le_of_dvd (by decide) this)
  have hc : a < c := by
    by_contra! h
    nlinarith only [hlt,hD,sq_nonneg b,mul_le_mul_of_nonneg_left h (show 0 ≤ a by omega)]
  have he : |b| ≠ a := by
    intro e
    apply hh
    rcases abs_choice b with h|h
    · rw [← h, e]
    · apply dvd_neg.mp
      rw [← h,e]
  have ham := h.2.2 a b c (by omega) hD (by
    simpa [Int.gcd] using pr_gcd (pr_cop hcop c)) hb hc.le
    (fun e => False.elim (he e)) (fun e => False.elim (hc.ne e))
  rcases ham with e|e|e
  · exact hh (by rw [e]; exact dvd_zero _)
  · exact hh (by rw [e])
  · exact hc.ne e

-- Integer part argument from A004432Spacing.interval_packing.
private theorem interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj

private theorem polar {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ t < Real.pi/2 ∧
      r^2=u^2+v^2 ∧ r * Real.cos t = u ∧ r * Real.sin t = v := by
  let w := 1+(v/u)^2
  have hw : 0 < w := by unfold w; positivity
  have hs : 0 < Real.sqrt w := by positivity
  refine ⟨u*Real.sqrt w, Real.arctan (v/u), by positivity,
    Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two _, ?_, ?_, ?_⟩
  · rw [mul_pow,Real.sq_sqrt hw.le]
    dsimp only [w]
    field_simp
  · rw [Real.cos_arctan]
    change u * Real.sqrt w * (1 / Real.sqrt w) = _
    field_simp
  · rw [Real.sin_arctan]
    change u * Real.sqrt w * (v / u / Real.sqrt w) = _
    field_simp

-- Reflections in both axes provide the half gaps at the endpoints.
private theorem angles (P : Finset ℕ) (u v : ℕ → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i ∧ 0 < v i ∧ u i^2 + v i^2 ≤ A*B ∧ A ≤ 2*u i*v i)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|) :
    (P.card : ℝ) ≤ Real.pi/2*B := by
  classical
  rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]; positivity
  choose r t hr ht ht' he hcos hsin using
    fun i : P => polar (hn i i.property).1 (hn i i.property).2.1
  have hr2 (i : P) : (r i)^2 ≤ A*B := (he i).trans_le (hn i i.property).2.2.1
  have ends (i : P) : 1 ≤ B*(2*t i) ∧ 1 ≤ B*(Real.pi-2*t i) := by
    have hh : A ≤ (r i)^2 * Real.sin (2*t i) := by
      rw [Real.sin_two_mul,show r i^2*(2*Real.sin (t i)*Real.cos (t i)) =
        2*(r i*Real.cos (t i))*(r i*Real.sin (t i)) by ring,hcos,hsin]
      exact (hn i i.property).2.2.2
    have aux (z : ℝ) (hz : 0 ≤ z) (hs : Real.sin z = Real.sin (2*t i)) : 1 ≤ B*z := by
      apply le_of_mul_le_mul_left _ hA
      rw [mul_one,← mul_assoc]
      rw [← hs] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (Real.sin_le hz) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hr2 i) hz))
    exact ⟨aux _ (by linarith [ht i] : 0 ≤ 2*t i) rfl,
      aux _ (by linarith [ht' i]) (Real.sin_pi_sub _)⟩
  let f (i : P) := B*t i-1/2
  have h0 (i : P) : 0 ≤ f i := by dsimp only [f]; linarith [(ends i).1]
  have h1 (i : P) : f i ≤ Real.pi/2*B-1 := by dsimp only [f]; linarith [(ends i).2]
  have h2 (i j : P) (hij : i ≠ j) : 1 ≤ |f i-f j| := by
    have hdet := hd i i.property j j.property (fun e => hij (Subtype.ext e))
    rw [← hcos i,← hsin j,← hsin i,← hcos j,
      show r i*Real.cos (t i)*(r j*Real.sin (t j))-r i*Real.sin (t i)*(r j*Real.cos (t j)) =
        r i*r j*Real.sin (t j-t i) by rw [Real.sin_sub]; ring,
      abs_mul,abs_of_pos (mul_pos (hr i) (hr j))] at hdet
    have hb : r i*r j ≤ A*B := by nlinarith only [hr2 i,hr2 j,sq_nonneg (r i-r j)]
    rw [abs_sub_comm,show f j-f i=B*(t j-t i) by dsimp only [f]; ring,abs_mul,abs_of_pos hB]
    apply le_of_mul_le_mul_left _ hA
    rw [mul_one,← mul_assoc]
    exact hdet.trans (mul_le_mul hb Real.abs_sin_le_abs (abs_nonneg _) (by positivity))
  have hs := interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at hs
  have hu : (P.card:ℝ) ≤ (⌊Real.pi/2*B-1⌋₊:ℝ)+1 := by exact_mod_cast hs
  linarith only [hu,Nat.floor_le ((h0 ⟨k,hk⟩).trans (h1 ⟨k,hk⟩))]

-- The parity sublattice x ≡ y (mod 2) has covolume two.
private def Vector (a b k d p : ℕ) : Prop :=
  ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ (d = 1 ∨ x%2=y%2) ∧
    (a:ℤ)*x^2 + (b:ℤ)*y^2 = (k:ℤ)*p

private def Lattice (m k d p : ℕ) : Prop :=
  ∃ a b : ℕ, a*b=m ∧ a.Coprime b ∧ Vector a b k d p

private theorem det_gap {a b k d x y u v : ℤ} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hk : ¬ (p:ℤ) ∣ k)
    (hd : d=1 ∨ d=2) (he : d=1 ∨ x%2=y%2) (hf : d=1 ∨ u%2=v%2)
    (h : a*x^2+b*y^2 = k*p) (g : a*u^2+b*v^2 = k*q) :
    d ≤ |x*v-y*u| := by
  have hn : x*v-y*u ≠ 0 := by
    intro hz
    let z := a*x*u+b*y*v
    have hz2 : z^2=k^2*(p:ℤ)*q := by
      rw [show k^2*(p:ℤ)*q=k*p*(k*q) by ring,← h,← g]
      dsimp only [z]
      linear_combination -a*b*(x*v-y*u)*hz
    have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hq' : ¬ (p:ℤ) ∣ q := by
      intro hd'
      exact hne ((Nat.dvd_prime hq).mp (by exact_mod_cast hd') |>.resolve_left hp.ne_one)
    have hh : ¬ (p:ℤ) ∣ k^2*(q:ℤ) := hpr.not_dvd_mul (fun h => hk (hpr.dvd_of_dvd_pow h)) hq'
    obtain ⟨l,hl⟩ := hpr.dvd_of_dvd_pow (show (p:ℤ) ∣ z^2 by
      rw [hz2]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    apply hh
    use l^2
    apply mul_left_cancel₀ hpr.ne_zero
    rw [hl] at hz2
    linear_combination -hz2
  have hh := abs_pos.mpr hn
  rcases hd with hd|hd
  · omega
  have he' := he.resolve_left (by omega)
  have hf' := hf.resolve_left (by omega)
  have hh' : x*v%2=y*u%2 := by rw [Int.mul_emod x,Int.mul_emod y,he',hf']
  rcases abs_choice (x*v-y*u) with e|e <;> omega

private theorem prime_not_k {p k : ℕ} (hp : p.Prime) (ho : 2 < p) (hk : k ∣ 4) :
    ¬ p ∣ k := by
  intro h
  have hd : p ∣ 2^2 := h.trans hk
  exact (not_le_of_gt ho) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd))

private theorem vector_flip {a b k d p : ℕ} (h : Vector a b k d p) : Vector b a k d p := by
  obtain ⟨x,y,hx,hy,hd,he⟩ := h
  exact ⟨y,x,hy,hx,hd.imp_right Eq.symm,by rwa [add_comm]⟩

private theorem vector_count {n X a b k d : ℕ} (hn : 0 < n) (hX : 0 < X)
    (hk : k ∣ 4) (hd : d=1 ∨ d=2) (hm : 4*d^2*(a*b)=k^2*n)
    (P : Finset ℕ) (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X)
    (hr : ∀ i ∈ P, Vector a b k d i) :
    (P.card : ℝ) ≤ Real.pi * X / Real.sqrt n := by
  classical
  have hk0 := Nat.pos_of_dvd_of_pos hk (by decide)
  have hd0 : 0 < d := by omega
  have hab : 0 < 4*d^2*(a*b) := hm.symm ▸ (by positivity : 0 < k^2*n)
  have hab' := Nat.pos_of_mul_pos_left hab
  have ha := Nat.pos_of_mul_pos_right hab'
  have hb := Nat.pos_of_mul_pos_left hab'
  let A := Real.sqrt a
  let B := Real.sqrt b
  let S := Real.sqrt n
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hS : 0 < S := by unfold S; positivity
  have habS : 2*d*A*B = (k:ℝ)*S := by
    have hh : (2*d*A*B)^2 = ((k:ℝ)*S)^2 := by
      unfold A B S
      simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [show (2:ℝ)^2=4 by norm_num, mul_assoc (4*(d:ℝ)^2)]
      exact_mod_cast hm
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hh
  have heX : d*A*B*(2*X/S) = (k:ℝ)*X := by
    rw [← mul_div_assoc,div_eq_iff hS.ne']
    linear_combination (X:ℝ)*habS
  have hrr : ∀ i ∈ P, ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ (d=1 ∨ x%2=y%2) ∧
      (a:ℤ)*x^2+(b:ℤ)*y^2=(k:ℤ)*i := hr
  choose! x y hx hy he hf using hrr
  rw [show Real.pi * X / Real.sqrt n = Real.pi/2*(2*X/S) by dsimp only [S]; ring]
  apply angles P (fun i => A*x i) (fun i => B*y i)
    (A:=(d:ℝ)*A*B) (by positivity) (by positivity)
  · intro i hi
    have hx1 : (1:ℝ) ≤ x i := by exact_mod_cast (show 1 ≤ x i from hx i hi)
    have hy1 : (1:ℝ) ≤ y i := by exact_mod_cast (show 1 ≤ y i from hy i hi)
    have hx0 := hx i hi
    have hy0 := hy i hi
    refine ⟨by positivity,by positivity,?_,?_⟩
    · rw [heX,mul_pow,mul_pow,show A^2=(a:ℝ) from Real.sq_sqrt (by positivity),
        show B^2=(b:ℝ) from Real.sq_sqrt (by positivity)]
      have hh : (a:ℝ)*(x i:ℝ)^2+(b:ℝ)*(y i:ℝ)^2=(k:ℝ)*i := by exact_mod_cast hf i hi
      rw [hh]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hp i hi).2.2) (by positivity)
    · calc (d:ℝ)*A*B ≤ 2*A*B := by gcongr; exact_mod_cast (show d ≤ 2 by omega)
           _ ≤ 2*A*B*((x i:ℝ)*y i) := le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hx1 hy1)
           _ = _ := by ring
  · intro i hi j hj hij
    have hg := det_gap (d:=(d:ℤ)) (hp i hi).1 (hp j hj).1 hij
      (by exact_mod_cast prime_not_k (hp i hi).1 (hp i hi).2.1 hk : ¬ (i:ℤ) ∣ k)
      (by exact_mod_cast hd) (by exact_mod_cast he i hi) (by exact_mod_cast he j hj)
      (hf i hi) (hf j hj)
    have hg' : (d:ℝ) ≤ |(x i:ℝ)*y j-(y i:ℝ)*x j| := by exact_mod_cast hg
    rw [show A*x i*(B*y j)-B*y i*(A*x j)=((x i:ℝ)*y j-(y i:ℝ)*x j)*A*B by ring,
      abs_mul,abs_mul,abs_of_pos hA,abs_of_pos hB]
    gcongr

-- A coprime factor of m is recovered from its set of prime divisors.
private theorem pair_inj {a b c d m : ℕ} (hm : 1 < m)
    (h : a*b=m) (hc : a.Coprime b) (g : c*d=m) (gc : c.Coprime d)
    (he : a.primeFactors=c.primeFactors) : a=c ∧ b=d := by
  have ha : a ≠ 0 := by intro e; rw [e,zero_mul] at h; omega
  have hC : c ≠ 0 := by intro e; rw [e,zero_mul] at g; omega
  have haD : a.Coprime d := by
    apply Nat.coprime_of_dvd'
    intro p hp hpa hpd
    have hpc := (Nat.mem_primeFactors.mp (he ▸ Nat.mem_primeFactors.mpr ⟨hp,hpa,ha⟩ :
      p ∈ c.primeFactors)).2.1
    exact (Nat.dvd_gcd hpc hpd).trans (by rw [gc.gcd_eq_one])
  have hcB : c.Coprime b := by
    apply Nat.coprime_of_dvd'
    intro p hp hpc hpb
    have hpa := (Nat.mem_primeFactors.mp (he.symm ▸ Nat.mem_primeFactors.mpr ⟨hp,hpc,hC⟩ :
      p ∈ a.primeFactors)).2.1
    exact (Nat.dvd_gcd hpa hpb).trans (by rw [hc.gcd_eq_one])
  have eq := Nat.dvd_antisymm (haD.dvd_of_dvd_mul_right (m:=c) (by rw [g,← h]; exact dvd_mul_right _ _))
    (hcB.dvd_of_dvd_mul_right (by rw [h,← g]; exact dvd_mul_right _ _))
  subst c
  exact ⟨rfl,mul_left_cancel₀ ha (h.trans g.symm)⟩

private theorem factor_key {m a b : ℕ} (hm : 1 < m) (h : a*b=m) :
    a.primeFactors ∈ m.primeFactors.powerset := by
  apply Finset.mem_powerset.mpr
  intro p hp
  obtain ⟨hp,hpa,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp, h ▸ dvd_mul_of_dvd_left hpa b,by omega⟩

private theorem lattice_count {n X m k d : ℕ} (hn : 0 < n) (hX : 0 < X)
    (hk : k ∣ 4) (hd : d=1 ∨ d=2) (hm : 1 < m) (he : 4*d^2*m=k^2*n)
    (P : Finset ℕ) (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X)
    (hr : ∀ i ∈ P, Lattice m k d i) :
    (P.card : ℝ) ≤ 2^m.primeFactors.card / 2 * (Real.pi * X / Real.sqrt n) := by
  classical
  unfold Lattice at hr
  choose! a b h hc hv using hr
  let f (i : ℕ) := (a i).primeFactors
  let g (i : ℕ) := (b i).primeFactors
  let S := m.primeFactors.powerset
  have h' (i : ℕ) (hi : i ∈ P) : b i*a i=m := by rw [mul_comm,h i hi]
  have hneq (i : ℕ) (hi : i ∈ P) : f i ≠ g i := by
    intro e
    have hh := (pair_inj hm (h i hi) (hc i hi) (h' i hi) (hc i hi).symm e).1
    have hh' := hc i hi
    rw [hh,Nat.coprime_self] at hh'
    have hh'' := h i hi
    rw [hh,hh',one_mul] at hh''
    omega
  let F (t : Finset ℕ) := P.filter (fun i => f i=t)
  let G (t : Finset ℕ) := P.filter (fun i => g i=t)
  have bound (t : Finset ℕ) : ((F t).card:ℝ)+(G t).card ≤ Real.pi*X/Real.sqrt n := by
    have hdj : Disjoint (F t) (G t) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨hi,e⟩ := Finset.mem_filter.mp hi
      exact hneq i hi (e.trans (Finset.mem_filter.mp hj).2.symm)
    rw [← Nat.cast_add,← Finset.card_union_of_disjoint hdj]
    have aux (i : ℕ) (hi : i ∈ F t ∪ G t) :
        i ∈ P ∧ ∃ u v : ℕ, u*v=m ∧ u.Coprime v ∧ u.primeFactors=t ∧ Vector u v k d i := by
      rcases Finset.mem_union.mp hi with hi|hi
      · obtain ⟨hi,e⟩ := Finset.mem_filter.mp hi
        exact ⟨hi,a i,b i,h i hi,hc i hi,e,hv i hi⟩
      · obtain ⟨hi,e⟩ := Finset.mem_filter.mp hi
        exact ⟨hi,b i,a i,h' i hi,(hc i hi).symm,e,vector_flip (hv i hi)⟩
    rcases (F t ∪ G t).eq_empty_or_nonempty with e|⟨j,hj⟩
    · rw [e,Finset.card_empty,Nat.cast_zero]; positivity
    obtain ⟨_,u,v,huv,huv',hu,hv'⟩ := aux j hj
    apply vector_count (a:=u) (b:=v) hn hX hk hd (by rw [huv,he]) _
      (fun i hi => hp i (aux i hi).1)
    intro i hi
    obtain ⟨_,U,V,hUV,hUV',hU,hV⟩ := aux i hi
    obtain ⟨rfl,rfl⟩ := pair_inj hm huv huv' hUV hUV' (hu.trans hU.symm)
    exact hV
  have hs := Finset.sum_le_sum (s:=S) (fun t _ => bound t)
  have hf : P.card = ∑ t ∈ S, (F t).card :=
    Finset.card_eq_sum_card_fiberwise (f:=f) (fun i hi => factor_key hm (h i hi))
  have hg : P.card = ∑ t ∈ S, (G t).card :=
    Finset.card_eq_sum_card_fiberwise (f:=g) (fun i hi => factor_key hm (h' i hi))
  rw [Finset.sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,← hf,← hg,
    Finset.sum_const,nsmul_eq_mul,show S.card=2^m.primeFactors.card from Finset.card_powerset _,
    Nat.cast_pow,Nat.cast_ofNat] at hs
  linarith only [hs]

-- Normalize a diagonal representation and keep track of the index of the lattice.
private theorem nonzero_coord {a b k n p : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hpn : ¬ p ∣ n) (hk : k ∣ 4) (hm : a*b ∣ n)
    (y : ℤ) (he : (b:ℤ)*y^2 = (k:ℤ)*p) : False := by
  have hb : ¬ (p:ℤ) ∣ b := by
    intro hd
    exact hpn ((dvd_mul_of_dvd_right (by exact_mod_cast hd) a).trans hm)
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hy : (p:ℤ) ∣ y^2 := (hpr.dvd_or_dvd (show (p:ℤ) ∣ b*y^2 by
    rw [he]; exact dvd_mul_left _ _)).resolve_left hb
  obtain ⟨z,hz⟩ := hpr.dvd_of_dvd_pow hy
  rw [hz] at he
  apply prime_not_k hp ho hk
  suffices hh : (p:ℤ) ∣ k by exact_mod_cast hh
  use (b:ℤ)*z^2
  apply mul_left_cancel₀ hpr.ne_zero
  linear_combination -he

private theorem to_lattice {a b k d n p : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hpn : ¬ p ∣ n) (hk : k ∣ 4) (hm : a*b ∣ n)
    (he : k = 1 ∨ a%2=1)
    {x y : ℤ} (hpar : d=1 ∨ x%2=y%2)
    (hv : (a:ℤ)*x^2 + (b:ℤ)*y^2 = (k:ℤ)*p) :
    Lattice (a*b) k d p := by
  have hx : x ≠ 0 := by
    intro e
    apply nonzero_coord hp ho hpn hk hm y
    simpa [e] using hv
  have hy : y ≠ 0 := by
    intro e
    apply nonzero_coord hp ho hpn hk (show b*a ∣ n by rwa [mul_comm]) x
    simpa [e] using hv
  have hc : a.Coprime b := by
    apply Nat.coprime_of_dvd'
    intro q hq hqa hqb
    have hd : (q:ℤ) ∣ (a:ℤ)*x^2+(b:ℤ)*y^2 :=
      dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast hqa) _) (dvd_mul_of_dvd_left (by exact_mod_cast hqb) _)
    rw [hv] at hd
    have hkp : q ∣ k*p := by exact_mod_cast hd
    rcases hq.dvd_mul.mp hkp with hqk|hqp
    · rcases he with e|e
      · rwa [e] at hqk
      have hh := hq.dvd_of_dvd_pow (show q ∣ 2^2 from hqk.trans hk)
      have e2 := ((Nat.dvd_prime Nat.prime_two).mp hh).resolve_left hq.ne_one
      rw [e2] at hqa
      omega
    · have hqp' := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
      subst q
      exact False.elim (hpn ((dvd_mul_of_dvd_left hqa b).trans hm))
  refine ⟨a,b,rfl,hc,|x|,|y|,abs_pos.mpr hx,abs_pos.mpr hy,?_,by rwa [sq_abs,sq_abs]⟩
  rcases abs_choice x with e|e <;> rcases abs_choice y with f|f <;> omega

private def Choices (n p : ℕ) : Prop :=
  (¬ 4 ∣ n ∧ Lattice n 4 2 p) ∨
  (4 ∣ n ∧ Lattice (n/4) 1 1 p) ∨
  (4 ∣ n ∧ ¬ 8 ∣ n ∧ Lattice (n/4) 2 2 p) ∨
  (32 ∣ n ∧ Lattice (n/16) 1 2 p)

private theorem div_four {n p a b : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hpn : ¬ p ∣ n) (hm : 16*(a*b)=n)
    {x y : ℤ} (hpar : x%2=y%2)
    (hv : (a:ℤ)*x^2+(b:ℤ)*y^2=(p:ℤ)) : Choices n p := by
  have hp2 := hp.eq_two_or_odd
  have hpodd : (p:ℤ)%2=1 := by
    have hmod := hp2.resolve_left (by omega)
    omega
  have heven : 2 ∣ a*b := by
    by_contra he
    have ha : (a:ℤ)%2 = 1 := by
      have hh : ¬ 2 ∣ a := fun e => he (dvd_mul_of_dvd_left e b)
      omega
    have hb : (b:ℤ)%2 = 1 := by
      have hh : ¬ 2 ∣ b := fun e => he (dvd_mul_of_dvd_right e a)
      omega
    have heq : x^2%2=y^2%2 := by rw [sq,sq,Int.mul_emod,Int.mul_emod y,hpar]
    have eq := congrArg (fun z : ℤ => z%2) hv
    change ((a:ℤ)*x^2+(b:ℤ)*y^2)%2=(p:ℤ)%2 at eq
    rw [Int.add_emod, Int.mul_emod,Int.mul_emod (b:ℤ),ha,hb,one_mul,one_mul,heq] at eq
    omega
  have hdiv : a*b ∣ n := hm ▸ dvd_mul_left _ _
  refine Or.inr (Or.inr (Or.inr ⟨by omega,?_⟩))
  rw [show n/16=a*b by omega]
  exact to_lattice hp ho hpn (by decide : 1 ∣ 4) hdiv (Or.inl rfl)
    (Or.inr hpar) (by simpa using hv)

private theorem div_two {n p a b : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hpn : ¬ p ∣ n) (hm : 4*(a*b)=n) (hab : 2 ∣ a+b)
    {x y : ℤ} (hpar : x%2=y%2)
    (hv : (a:ℤ)*x^2+(b:ℤ)*y^2=2*(p:ℤ)) : Choices n p := by
  by_cases ha : 2 ∣ a
  · have hb : 2 ∣ b := by omega
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    apply div_four (a:=u) (b:=v) hp ho hpn (by linarith only [hm]) hpar
    push_cast at hv
    linarith only [hv]
  have hodd : (a*b)%2=1 := by rw [Nat.mul_mod,show a%2=1 by omega,show b%2=1 by omega]
  refine Or.inr (Or.inr (Or.inl ⟨by omega,by omega,?_⟩))
  rw [show n/4=a*b by omega]
  exact to_lattice hp ho hpn (by decide : 2 ∣ 4) (hm ▸ dvd_mul_left _ _ : a*b ∣ n)
    (Or.inr (by omega)) (Or.inr hpar) (by simpa using hv)

private theorem diagonal {n p : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hpn : ¬ p ∣ n) {A B x y : ℤ} (hA : 0 < A) (hB : 0 < B) (hm : A*B=n)
    (hab : 4 ∣ A+B) (hpar : x%2=y%2)
    (hv : A*x^2+B*y^2=4*(p:ℤ)) : Choices n p := by
  let a := A.toNat
  let b := B.toNat
  have ea : (a:ℤ)=A := Int.toNat_of_nonneg hA.le
  have eb : (b:ℤ)=B := Int.toNat_of_nonneg hB.le
  rw [← ea,← eb] at hm hab hv
  have he : a*b=n := by exact_mod_cast hm
  by_cases ha : 2 ∣ a
  · have hb : 2 ∣ b := by omega
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv'⟩ := hb
    rw [hu,hv'] at he hab hv
    push_cast at hv hab
    apply div_two (a:=u) (b:=v) hp ho hpn (by linarith only [he]) (by omega) hpar
    linarith only [hv]
  have hodd : (a*b)%2=1 := by rw [Nat.mul_mod,show a%2=1 by omega,show b%2=1 by omega]
  refine Or.inl ⟨by omega,?_⟩
  rw [← he]
  exact to_lattice hp ho hpn (dvd_refl 4) (dvd_of_eq he) (Or.inr (by omega)) (Or.inr hpar)
    (by simpa using hv)

private theorem choices {n p : ℕ} (h : hasOneClassPerGenus n)
    (hp : p.Prime) (ho : 2 < p)
    (hs : ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) : Choices n p := by
  obtain ⟨t,ht,he⟩ := hs
  let : Fact p.Prime := ⟨hp⟩
  have hpn : ¬ p ∣ n := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff n p).mpr hd,add_zero] at he
    exact ht (eq_zero_of_pow_eq_zero he)
  have hnd : ¬ (p:ℤ) ∣ (t.val:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using ht
  have hd : (p:ℤ) ∣ (t.val:ℤ)^2+n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using he
  obtain ⟨e,f,hD,hcop,_⟩ := split_aux h.2.1 (by exact_mod_cast hp.pos : 0 < (p:ℤ))
    (odd_cop hp (by omega)) (coprime_prime hp hnd) hd
  obtain ⟨a,b,c,x,y,ha,hdisc,hab,hac,hb,hpr,hv⟩ :=
    reduce (p:=p) h.1 ⟨p,by exact_mod_cast hp.pos,e,f,1,0,hD,pr_cop hcop f,by ring⟩
  have ham := h.2.2 a b c ha hdisc (by simpa [Int.gcd] using pr_gcd hpr)
    hab hac (fun _ => hb) (fun _ => hb)
  rw [abs_of_nonneg hb] at hab
  rcases ham with e|e|e
  · subst b
    have hc := ha.trans_le hac
    let A := a.toNat
    let C := c.toNat
    have ea : (A:ℤ)=a := Int.toNat_of_nonneg ha.le
    have ec : (C:ℤ)=c := Int.toNat_of_nonneg hc.le
    have heq : 4*(A*C)=n := by
      have hh : 4*((A:ℤ)*C)=(n:ℤ) := by rw [ea,ec]; linarith only [hdisc]
      exact_mod_cast hh
    refine Or.inr (Or.inl ⟨by omega,?_⟩)
    rw [show n/4=A*C by omega]
    apply to_lattice hp ho hpn (by decide : 1 ∣ 4) (heq ▸ dvd_mul_left _ _ : A*C ∣ n)
      (Or.inl rfl) (x:=x) (y:=y) (Or.inl rfl)
    rw [ea,ec]
    simpa using hv
  · subst b
    apply diagonal hp ho hpn ha (by omega : 0 < 4*c-a) (by linarith only [hdisc])
      (by omega) (by omega : (2*x+y)%2=y%2)
    linear_combination 4*hv
  · subst c
    apply diagonal hp ho hpn (by omega : 0 < 2*a+b) (by omega : 0 < 2*a-b)
      (by linarith only [hdisc]) (by omega) (by omega : (x+y)%2=(x-y)%2)
    linear_combination 4*hv

private theorem factor_bound {n m : ℕ} (hn : 0 < n) (hm : m ∣ n) :
    (2:ℝ)^m.primeFactors.card / 2 ≤ 2^(n.primeFactors.erase 2).card := by
  have hsub : m.primeFactors ⊆ insert 2 (n.primeFactors.erase 2) := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun h =>
      Finset.mem_erase.mpr ⟨h,Nat.mem_primeFactors.mpr ⟨hp,hd.trans hm,hn.ne'⟩⟩)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _)] at hc
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) hc

private theorem factor_bound_odd {n m : ℕ} (hn : 0 < n) (hm : m ∣ n) (ho : ¬ 2 ∣ m) :
    (2:ℝ)^m.primeFactors.card / 2 ≤ 2^(n.primeFactors.erase 2).card / 2 := by
  have hsub : m.primeFactors ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_erase.mpr ⟨fun e => ho (e ▸ hd),Nat.mem_primeFactors.mpr ⟨hp,hd.trans hm,hn.ne'⟩⟩
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Finset.card_le_card hsub)) (by norm_num)

theorem count_split {n X : ℕ} (hn : 7392 < n) (hX : 0 < X) (h : hasOneClassPerGenus n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) :
    (P.card : ℝ) ≤ (Real.pi * ((if 32 ∣ n then (2:ℝ) else if 4 ∣ n then 1 else 1/2) * 2 ^ (n.primeFactors.erase 2).card) / Real.sqrt (n : ℝ)) * (X : ℝ) := by
  classical
  have hp' (i : ℕ) (hi : i ∈ P) : i.Prime ∧ 2 < i ∧ i ≤ X :=
    ⟨(hp i hi).1,(hp i hi).2.1,(hp i hi).2.2.1⟩
  have hc (i : ℕ) (hi : i ∈ P) := choices h (hp i hi).1 (hp i hi).2.1 (hp i hi).2.2.2
  have hn0 := h.1
  let L : ℝ := Real.pi * X / Real.sqrt n
  let T : ℝ := 2 ^ (n.primeFactors.erase 2).card
  have hL : 0 ≤ L := by unfold L; positivity
  have bound {m k d : ℕ} {C : ℝ} (hk : k ∣ 4) (hd : d=1 ∨ d=2) (hm : 1 < m)
      (he : 4*d^2*m=k^2*n) (hf : (2:ℝ)^m.primeFactors.card/2 ≤ C)
      (Q : Finset ℕ) (hs : Q ⊆ P) (hr : ∀ i ∈ Q, Lattice m k d i) :
      (Q.card:ℝ) ≤ C*L :=
    (lattice_count hn0 hX hk hd hm he Q (fun i hi => hp' i (hs hi)) hr).trans
      (mul_le_mul_of_nonneg_right hf hL)
  rw [show (Real.pi * ((if 32 ∣ n then (2:ℝ) else if 4 ∣ n then 1 else 1/2) * T)
      / Real.sqrt n) * X = (if 32 ∣ n then (2:ℝ) else if 4 ∣ n then 1 else 1/2)*T*L by
      unfold L; ring]
  by_cases h4 : 4 ∣ n
  · have hm4 : n/4 ∣ n := ⟨4,by omega⟩
    let f := Lattice (n/4) 1 1
    let Q := P.filter f
    let R := P.filter (fun i => ¬f i)
    have hQ : Q ⊆ P := Finset.filter_subset _ _
    have hR : R ⊆ P := Finset.filter_subset _ _
    have hx (i : ℕ) (hi : i ∈ R) :
        (¬ 8 ∣ n ∧ Lattice (n/4) 2 2 i) ∨ (32 ∣ n ∧ Lattice (n/16) 1 2 i) := by
      rcases hc i (hR hi) with H|H|H|H
      · exact False.elim (H.1 h4)
      · exact False.elim ((Finset.mem_filter.mp hi).2 H.2)
      · exact Or.inl H.2
      · exact Or.inr H
    have qa := bound (m:=n/4) (k:=1) (d:=1) (by decide) (by decide) (by omega)
      (by norm_num; omega) (factor_bound hn0 hm4) Q hQ (fun i hi => (Finset.mem_filter.mp hi).2)
    have hsum : (P.card:ℝ) = Q.card + (R.card:ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s:=P) f).symm
    rw [hsum]
    by_cases h32 : 32 ∣ n
    · rw [if_pos h32]
      have hm16 : n/16 ∣ n := ⟨16,by omega⟩
      have ra := bound (m:=n/16) (k:=1) (d:=2) (by decide) (by decide) (by omega)
        (by norm_num; omega) (factor_bound hn0 hm16) R hR (fun i hi =>
          ((hx i hi).resolve_left (by rintro ⟨hh,_⟩; omega)).2)
      unfold T
      linarith only [qa,ra]
    rw [if_neg h32,if_pos h4,one_mul]
    by_cases h8 : 8 ∣ n
    · have hR0 : R = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact (hx i hi).elim (fun hh => hh.1 h8) (fun hh => h32 hh.1)
      rw [hR0,Finset.card_empty,Nat.cast_zero,add_zero]
      exact qa
    have hf := factor_bound_odd hn0 hm4 (by omega)
    have qb := bound (m:=n/4) (k:=1) (d:=1) (by decide) (by decide) (by omega)
      (by norm_num; omega) hf Q hQ (fun i hi => (Finset.mem_filter.mp hi).2)
    have rb := bound (m:=n/4) (k:=2) (d:=2) (by decide) (by decide) (by omega)
      (by norm_num; omega) hf R hR (fun i hi => ((hx i hi).resolve_right (fun hh => h32 hh.1)).2)
    unfold T
    linarith only [qb,rb]
  · have hodd : ¬ 2 ∣ n := by have := h.2.1; omega
    rw [if_neg (by omega : ¬32 ∣ n),if_neg h4,one_div,inv_mul_eq_div]
    apply bound (m:=n) (k:=4) (d:=2) (by decide) (by decide) (by omega)
      (by norm_num) (factor_bound_odd hn0 (dvd_refl n) hodd) P (Finset.Subset.refl _)
    intro i hi
    rcases hc i hi with H|H|H|H
    · exact H.2
    · exact False.elim (h4 H.1)
    · exact False.elim (h4 H.1)
    · have := H.1
      omega

end OneClassTheory

namespace A309129Not7
open OMA.S_oeis_a309129 A309129Order

private theorem ramified {m x u y : ℕ} (ht : IsTerm m) (hs : Squarefree m)
    (hu : u ∣ m+x^2) (h4 : ¬4 ∣ u) (h2 : 2 ∣ u → 2 ∣ y) (hxy : x ∣ y)
    (hpr : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ u → p*p ≤ m) : u ∣ y := by
  have aux (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ u) : p ∣ x := by
    have hh := hd.trans hu
    have hpm : p ∣ m := by
      by_contra hn
      apply ht.2 p hp hne (hpr p hp hne hd) hn
      have h := (ZMod.natCast_eq_zero_iff _ p).mpr hh
      push_cast at h ⊢
      exact ⟨(x : ZMod p), by rw [← sq]; linear_combination -h⟩
    exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpm).mp hh)
  have su : Squarefree u := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    by_cases h : p = 2
    · subst p
      exact h4 hd
    have hpx := aux p hp h ((dvd_mul_right p p).trans hd)
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
    have hh : p*p ∣ x^2 := by rw [sq]; exact mul_dvd_mul hpx hpx
    exact (Nat.dvd_add_left hh).mp (hd.trans hu)
  have he : u = Nat.gcd u y := by
    apply (Nat.Squarefree.ext_iff su (su.squarefree_of_dvd (Nat.gcd_dvd_left u y))).mpr
    intro p hp
    refine ⟨fun h => Nat.dvd_gcd h ?_,fun h => h.trans (Nat.gcd_dvd_left _ _)⟩
    by_cases hne : p = 2
    · subst p
      exact h2 h
    exact (aux p hp hne h).trans hxy
  exact he ▸ Nat.gcd_dvd_right u y

private theorem large {m x u : ℕ} (ht : IsTerm m) (hs : Squarefree m)
    (hm : m%4 = 1 ∨ m%4 = 2) (hu : u ∣ m+x^2) (hx : 0 < x)
    (hl : 2*x < u) (hb : u^2 < 4*m) : m < u^2 ∧ u%2=1 := by
  have h4 : ¬4 ∣ u := by
    intro h
    have hc := Nat.dvd_iff_mod_eq_zero.mp (h.trans hu)
    have hxx : x^2%4=0 ∨ x^2%4=1 := by
      rw [Nat.pow_mod]
      have hx4 := Nat.mod_lt x (by decide : 0 < 4)
      interval_cases x%4 <;> decide
    omega
  by_contra hh
  have hd : u ∣ 2*x := by
    refine ramified ht hs hu h4 (fun _ => dvd_mul_right _ _) (dvd_mul_left _ _) ?_
    intro p hp hne hpu
    by_contra! h
    obtain ⟨k,hk⟩ := hpu
    have h1 : k = 1 := by
      by_contra hk'
      have h2 : 2*p ≤ u := by
        have h0 : 0 < k := Nat.pos_of_mul_pos_left (show 0<p*k by omega)
        rw [hk,mul_comm 2]
        exact Nat.mul_le_mul_left p (by omega)
      nlinarith
    rw [h1,mul_one] at hk
    subst u
    exact hh ⟨by nlinarith, hp.eq_two_or_odd.resolve_left hne⟩
  exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) hd)

private theorem strict_four {m a x c : ℕ} (ht : IsTerm m) (hs : Squarefree m)
    (hm : m%4 = 1 ∨ m%4 = 2) (hx : 0 < x) (hxa : 2*x < a) (hac : a < c)
    (he : a*c=m+x^2) : False := by
  have ha : 3*a^2 < 4*m := by nlinarith
  obtain ⟨hl,ho⟩ := large ht hs hm (show a ∣ m+x^2 by rw [← he]; exact dvd_mul_right _ _)
    hx hxa (by omega)
  have hc : 4*c < 5*a := by
    by_contra! h
    nlinarith
  have hc' : c^2 < 4*m := by nlinarith
  have hco := (large ht hs hm (show c ∣ m+x^2 by rw [← he]; exact dvd_mul_left _ _)
    hx (by omega) hc').2
  let u := a+c-2*x
  have hu : u+2*x=a+c := by dsimp [u]; omega
  have h1 : a-x+x=a := by omega
  have heq : u*a=m+(a-x)^2 := by
    nlinarith [congrArg (fun z => z*a) hu, congrArg (fun z => z^2) h1, congrArg (fun z => z*x) h1]
  have h2 : u*a < 2*m := by nlinarith
  have hb : u^2 < 4*m := by
    have hu' : u < 2*a := by
      by_contra! h
      nlinarith
    nlinarith
  have hodd := (large ht hs hm (show u ∣ m+(a-x)^2 by rw [← heq]; exact dvd_mul_right _ _)
      (by omega) (by omega) hb).2
  omega

private theorem strict_three {m a b c : ℕ} (ht : IsTerm m) (hs : Squarefree m)
    (hm : m%8=3) (hb : 0 < b) (hba : b < a) (hac : a < c)
    (he : 4*a*c=m+b^2) : False := by
  have ha : ¬2 ∣ a := by
    rintro ⟨d,rfl⟩
    have hd : 8 ∣ m+b^2 := ⟨d*c,by linarith⟩
    have h := Nat.dvd_iff_mod_eq_zero.mp hd
    have hh : b^2%8=0 ∨ b^2%8=1 ∨ b^2%8=4 := by
      rw [Nat.pow_mod]
      have hb8 := Nat.mod_lt b (by decide : 0 < 8)
      interval_cases b%8 <;> decide
    omega
  have hdiv : a ∣ m+b^2 := ⟨4*c,by linarith⟩
  have hd : a ∣ b := by
    refine ramified ht hs hdiv (fun h => ha (dvd_trans (by decide : 2 ∣ 4) h))
      (fun h => (ha h).elim) (dvd_refl _) ?_
    intro p hp _ hpa
    have h := Nat.le_of_dvd (show 0<a by omega) hpa
    nlinarith
  exact hba.not_ge (Nat.le_of_dvd hb hd)

theorem mod8_3_one_class {m : ℕ} (hm : 0 < m) (hs : Squarefree m)
    (h3 : m % 8 = 3) (ht : IsTerm m) : hasOneClassPerGenus m := by
  refine ⟨hm, Or.inr (by omega), ?_⟩
  intro a b c _ hD _ hb hac hb' _
  by_contra! h
  have he : |b| < a := lt_of_le_of_ne hb (by
    intro e
    have hh := hb' e
    rw [abs_of_nonneg hh] at e
    exact h.2.1 e)
  have hc : a < c := lt_of_le_of_ne hac h.2.2
  have hb0 := abs_pos.mpr h.1
  apply strict_three (a:=a.toNat) (b:=|b|.toNat) (c:=c.toNat) ht hs h3
    (by omega) (by omega) (by omega)
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg (show 0≤a by omega),Int.toNat_of_nonneg (show 0≤c by omega),
    Int.toNat_of_nonneg hb0.le,sq_abs]
  linarith

theorem mod4_12_one_class {m : ℕ} (hm : 0 < m) (hs : Squarefree m)
    (h4 : m % 4 = 1 ∨ m % 4 = 2) (ht : IsTerm m) : hasOneClassPerGenus (4 * m) := by
  refine ⟨by omega, Or.inl (by omega), ?_⟩
  intro a b c _ hD _ hb hac hb' _
  by_contra! h
  have he : |b| < a := lt_of_le_of_ne hb (by
    intro e
    have hh := hb' e
    rw [abs_of_nonneg hh] at e
    exact h.2.1 e)
  have hc : a < c := lt_of_le_of_ne hac h.2.2
  push_cast at hD
  have h2 : (2:ℤ) ∣ |b| := by
    have hp : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    apply hp.dvd_of_dvd_pow (n:=2)
    rw [sq_abs]
    exact ⟨2*(a*c-m),by linarith only [hD]⟩
  obtain ⟨x,hx⟩ := h2
  have hx0 := abs_pos.mpr h.1
  apply strict_four (a:=a.toNat) (x:=x.toNat) (c:=c.toNat) ht hs
    (by omega) (by omega) (by omega) (by omega)
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg (show 0≤a by omega),Int.toNat_of_nonneg (show 0≤c by omega),
    Int.toNat_of_nonneg (show 0≤x by omega)]
  have heq : b^2=(2*x)^2 := by rw [← hx,sq_abs]
  linarith only [hD,heq]

end A309129Not7

namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

def OddSplit (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n : ZMod p)=0

open Classical in
noncomputable def splitInd (n p : ℕ) : ℝ := if OddSplit n p then 1 else 0

end A004432Spacing

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in

noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2

def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x

def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3

def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega

abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key

abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith

abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring

abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le

abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]

abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega

abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring

abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num

abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith

abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _

abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring

abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt

abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]

variable (q R : ℕ)

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH

  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle

  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum

  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

end A004432Det.Divisibility

namespace A004432Det

abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this

  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring

abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl

abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith

abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this

abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m

  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega

abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]

abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)

abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩

abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩

end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det

namespace A004432DetComparison

open Real

private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

/-- Split-prime weight between the fourth and fifth powers of the conductor. -/
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring

/-- Split-prime weight from half the square root of the radicand up to the
auxiliary prime. Here `l` is the logarithm of the lower endpoint. -/
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring

/-- The two finite-height error terms in the determinant bound cost at most one. -/
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- At the finite sieve boundary the logarithm of `4n` already exceeds 22. -/
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith

/-- The determinant and the mass of the split, ramified and inert primes
give contradictory bounds for the inert weight. -/
abbrev critical_mass_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/128)*y+9/128)
    (hW : W ≤ t/4+1) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]

end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p

open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p

private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩

private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p

/-- The two small primes cost at most one. Every remaining exceptional
prime divides the radicand and its weight is at most one fourth of its logarithm. -/
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)

abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]

/-- Once the split primes below the cutoff have been excluded, the
determinant's inert sum and the interval estimate cover every unramified prime. -/
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)

abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p

abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he

/-- A prime past the radicand cannot ramify. If this entire interval had
no inert prime, its full prime weight would equal its split weight. -/
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]

abbrev lower_cutoff {n : ℕ} (hfour : ¬4 ∣ n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n) :
    ∀ p, Split n p → ⌊Real.sqrt n/2⌋₊ < p := by
  intro p hp
  have hne : n ≠ 4*p^2 := fun e => hfour ⟨p^2,e⟩
  have hlt : n < 4*p^2 := lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
  have hlt' : (n:ℝ) < 4*(p:ℝ)^2 := by exact_mod_cast hlt
  have hs := (Real.sqrt_lt (Nat.cast_nonneg n)
    (show 0 ≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only [hlt'])
  apply (Nat.floor_lt (show 0 ≤ Real.sqrt n/2 by positivity)).mpr
  linarith

end A004432PrimeMass

namespace A004432PrimeMass

open Finset Real A004432DetComparison

/-- The counting estimate and the determinant bound exclude a bad radicand
once its root multiplicity satisfies the displayed inequality. -/
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 64*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n)
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd : 64*m*t ≤ s := by simpa [t,q,s] using hdensity
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25/128*y+9/128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1) := total_le hn0 (lower_cutoff hfour hsmall)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R-(I+S) ≤ t/4+1 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr

end A004432PrimeMass

namespace A003171DetBridge

open Finset Real A004432DetComparison A004432PrimeMass

/-- Tightened determinant error bound using `4096 <= R` (`sqrt R >= 64`). -/
private theorem determinant_errors_half {R S I : ℝ} (hR : 4096 ≤ R) (hS : R ≤ 16 * S)
    (hI : I ≤ Real.log R + 3 / 2) :
    I / (2 * S) + 6 * Real.log R / R ≤ 1 / 2 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2 * S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 64 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2 * Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I / (2 * S) ≤ (8 * (Real.log R + 3 / 2)) / R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3 / 2)
    nlinarith only [hr, hr']
  calc
    I / (2 * S) + 6 * Real.log R / R ≤ (8 * (Real.log R + 3 / 2)) / R + 6 * Real.log R / R :=
      add_le_add_left hfrac _
    _ ≤ 1 / 2 := by
      rw [← add_div, div_le_iff₀ hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- Elementary `log p <= k * log 2 + p / 2^k - 1` helper for fixed prime upper bounds. -/
private theorem log_le_pow2 {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Real.log p ≤ (k : ℝ) * Real.log 2 + p / (2 : ℝ) ^ k - 1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp h2k)
  rw [Real.log_div hp.ne' h2k.ne', Real.log_pow] at h1
  linarith

/-- For every `p >= 37`, `log p / p <= 1 / 10`. -/
private theorem weight_le_one_tenth {p : ℕ} (hp : 37 ≤ p) : weight p ≤ 1 / 10 := by
  unfold weight
  have hpR : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_iff₀ hp0]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (p : ℝ) / 37 by positivity)
  rw [Real.log_div hp0.ne' (by norm_num)] at h1
  have h37 := log_le_pow2 (show (0 : ℝ) < 37 by norm_num) 5
  have h2 := Real.log_two_lt_d9
  norm_num at h37
  linarith

/-- Sum of `log p / p` over the first 11 primes `{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}` is `<= 2.45`. -/
private theorem small_ramified_sum :
    (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), weight p) ≤ 2.45 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have w2 : weight 2 ≤ 0.3466 := by unfold weight; norm_num; linarith
  have w3 : weight 3 ≤ 0.379 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 3 by norm_num) 2; norm_num at h ⊢; linarith
  have w5 : weight 5 ≤ 0.328 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 5 by norm_num) 2; norm_num at h ⊢; linarith
  have w7 : weight 7 ≤ 0.280 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 7 by norm_num) 3; norm_num at h ⊢; linarith
  have w11 : weight 11 ≤ 0.224 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 11 by norm_num) 3; norm_num at h ⊢; linarith
  have w13 : weight 13 ≤ 0.199 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 13 by norm_num) 4; norm_num at h ⊢; linarith
  have w17 : weight 17 ≤ 0.167 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 17 by norm_num) 4; norm_num at h ⊢; linarith
  have w19 : weight 19 ≤ 0.156 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 19 by norm_num) 4; norm_num at h ⊢; linarith
  have w23 : weight 23 ≤ 0.139 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 23 by norm_num) 5; norm_num at h ⊢; linarith
  have w29 : weight 29 ≤ 0.117 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 29 by norm_num) 5; norm_num at h ⊢; linarith
  have w31 : weight 31 ≤ 0.111 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 31 by norm_num) 5; norm_num at h ⊢; linarith
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  linarith

open Classical in
/-- When `D` has at most 11 distinct odd prime factors, the exceptional (ramified) weight is `<= 3.65`. -/
private theorem exceptional_weight_small_omega {D R : ℕ} (hD : 0 < D)
    (hr : ((Nat.primeFactors D).filter (· ≠ 2)).card ≤ 11) :
    (∑ p ∈ (Nat.primesLE R).filter (fun p => ¬ Inert D p ∧ ¬ Split D p), weight p) ≤ 3.65 := by
  classical
  let E := (Nat.primesLE R).filter (fun p => ¬ Inert D p ∧ ¬ Split D p)
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
  have hEsub : E ⊆ insert 2 ((Nat.primeFactors D).filter (· ≠ 2)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprime : p.Prime := (Nat.mem_primesLE.mp hp'.1).2
    by_cases h2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl h2)
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, ?_, hD.ne'⟩, h2⟩
      by_contra hnd
      have hp2 : 2 < p := by have := hprime.two_le; omega
      have hne0 : (-(D : ZMod p)) ≠ 0 := by
        intro hz
        have hzero : (D : ZMod p) = 0 := neg_eq_zero.mp hz
        exact hnd ((ZMod.natCast_eq_zero_iff D p).mp hzero)
      by_cases hsq : IsSquare (-(D : ZMod p))
      · obtain ⟨t, ht⟩ := hsq
        have ht0 : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; exact hne0 ht
        apply hp'.2.2
        refine ⟨hprime, hp2, t, ht0, ?_⟩
        rw [sq, ← ht, neg_add_cancel]
      · apply hp'.2.1
        intro r hr
        apply hsq
        refine ⟨r, ?_⟩
        rw [← sq]
        simpa using hr.symm
  have hEcard : E.card ≤ 12 := by
    calc E.card ≤ (insert 2 ((Nat.primeFactors D).filter (· ≠ 2))).card := Finset.card_le_card hEsub
      _ ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 12 := by omega
  have hsplit : (∑ p ∈ E, weight p) = (∑ p ∈ E.filter (· ∈ S), weight p) +
      (∑ p ∈ E.filter (· ∉ S), weight p) := (Finset.sum_filter_add_sum_filter_not E (· ∈ S) weight).symm
  have h1 : (∑ p ∈ E.filter (· ∈ S), weight p) ≤ ∑ p ∈ S, weight p :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
  have h2 : (∑ p ∈ E.filter (· ∉ S), weight p) ≤ 1.2 := by
    have hge37 : ∀ p ∈ E.filter (· ∉ S), 37 ≤ p := by
      intro p hp
      obtain ⟨hpE, hpS⟩ := Finset.mem_filter.mp hp
      have hpr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpE).1).2
      by_contra! hlt
      have hmem : ∀ q : ℕ, q < 37 → q.Prime → q ∈ S := by decide
      exact hpS (hmem p hlt hpr)
    calc (∑ p ∈ E.filter (· ∉ S), weight p)
        ≤ ∑ _p ∈ E.filter (· ∉ S), ((1 : ℝ) / 10) :=
          Finset.sum_le_sum fun p hp => weight_le_one_tenth (hge37 p hp)
      _ = ((E.filter (· ∉ S)).card : ℝ) * (1 / 10) := by simp
      _ ≤ 12 * (1 / 10) := by
          have hc : ((E.filter (· ∉ S)).card : ℝ) ≤ 12 := by
            exact_mod_cast (Finset.card_filter_le E (· ∉ S)).trans hEcard
          linarith
      _ = 1.2 := by norm_num
  have hS := small_ramified_sum
  linarith

private theorem split_to_int {n p : ℕ} (hs : Split n p) :
    p.Prime ∧ p ≠ 2 ∧ ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, r, hr0, heq⟩ := hs
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hp, by omega, (r.val : ℤ), ?_, ?_⟩
  · intro hd
    have hz : ((r.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    exact hr0 hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa [ZMod.natCast_zmod_val] using heq

private theorem log_ge_22_5 {D : ℕ} (hD : 1652555776 ≤ D) :
    22.5 ≤ Real.log ((4 * D : ℕ) : ℝ) := by
  have hge : (2 : ℝ) ^ 32 * (3 / 2 : ℝ) ≤ ((4 * D : ℕ) : ℝ) := by
    have : 6442450944 ≤ 4 * D := by omega
    have hR : (6442450944 : ℝ) ≤ ((4 * D : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlog := Real.log_le_log (by positivity) hge
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hlog
  have h2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have hinv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    have hneg : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hcast : ((4 * D : ℕ) : ℝ) = 4 * (D : ℝ) := by push_cast; ring
  norm_num at hlog
  rw [← hcast] at hlog
  linarith

/-- Core analytic contradiction for `D >= 1,652,555,776` with zero odd split primes `< sqrt(D)/2`
and angular split-prime count `P(X) <= pi * h * X / sqrt(D)` for `X >= sqrt(D)/4`, under either
`(r <= 11 ∧ h * 28 * log(4D) <= sqrt(D))` or `h * 32 * log(4D) <= sqrt(D)`. -/
theorem contra_large_3171 {D h : ℕ} (hD : 1652555776 ≤ D) (_hh : 0 < h)
    (hno_small : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < D →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (D : ℤ)))
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 4 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ Real.pi * (h : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)))
    (hbound : (((Nat.primeFactors D).filter (· ≠ 2)).card ≤ 11 ∧
                (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ)) ∨
              (h : ℝ) * 32 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ)) : False := by
  classical
  let q := 4 * D
  let s := Real.sqrt (D : ℝ)
  let t := Real.log (q : ℝ)
  have hD0 : 0 < D := by omega
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hDR
  have hDq : D ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q ^ 4 := Nat.le_pow (by decide)
  have hq45 : q ^ 4 ≤ q ^ 5 := Nat.pow_le_pow_right (hD0.trans_le hDq) (by decide)
  have hDqR : (D : ℝ) ≤ q := by exact_mod_cast hDq
  have hs40k : (40000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 40000 ^ 2 ≤ D by omega))
  have hsN : s ≤ D := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hD0))
  have hlowR : s ≤ ((q ^ 4 : ℕ) : ℝ) := hsN.trans (by exact_mod_cast hDq.trans hq4)
  have he : Real.exp 1 ≤ s / 2 := by linarith [Real.exp_one_lt_three]
  have he' : Real.exp 1 ≤ ((q ^ 4 : ℕ) : ℝ) := by linarith
  have ht : 22.5 ≤ t := by simpa [t, q] using log_ge_22_5 hD
  have ht0 : 0 < t := by linarith
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  -- Unified helper given C in {28, 32} and B = pi / (C * t):
  have habel_of_C : ∀ {C : ℝ}, 0 < C → (h : ℝ) * C * t ≤ s →
      ∀ {a b : ℝ}, s / 2 ≤ a → a ≤ b →
      splitInterval D ⌊a⌋₊ ⌊b⌋₊ ≤ (Real.pi / (C * t)) *
        (Real.log a + (Real.log b ^ 2 - Real.log a ^ 2) / 2) := by
    intro C hC hCs a b ha hab
    have hae : Real.exp 1 ≤ a := he.trans ha
    have hEq : splitInterval D ⌊a⌋₊ ⌊b⌋₊ =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log (k : ℝ) / k) * A004432Spacing.splitInd D k := rfl
    rw [hEq]
    have hB := A004432Spacing.affine_weight_bound (A004432Spacing.splitInd D)
      (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num)
      (A := 0) (B := Real.pi / (C * t)) hae hab (by
        intro u hu
        have hu0 : 0 < u := (Real.exp_pos 1).trans_le (hae.trans hu.1)
        have hfl_ge : s / 4 ≤ (⌊u⌋₊ : ℝ) := by
          have hlt := Nat.lt_floor_add_one u
          linarith [ha, hu.1, hs40k]
        let P := (Icc 0 ⌊u⌋₊).filter (A004432Spacing.OddSplit D)
        have hP (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp hp
        have H := hcard ⌊u⌋₊ hfl_ge P
          (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.1, (Finset.mem_Icc.mp (hP p hp).1).2,
            (hP p hp).2.2.2⟩)
        have hc : (∑ k ∈ Icc 0 ⌊u⌋₊, A004432Spacing.splitInd D k) = (P.card : ℝ) := by
          simp [A004432Spacing.splitInd, P, Finset.sum_boole]
        rw [hc, zero_add]
        have hfl_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
        have hstep1 : Real.pi * (h : ℝ) * ((⌊u⌋₊ : ℝ) / s) ≤ Real.pi * (h : ℝ) * (u / s) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfl_le hs0.le) (by positivity)
        have hstep2 : Real.pi * (h : ℝ) * (u / s) ≤ Real.pi / (C * t) * u := by
          have hCt : 0 < C * t := by positivity
          rw [show Real.pi * (h : ℝ) * (u / s) = (Real.pi * u) * ((h : ℝ) / s) by ring,
              show Real.pi / (C * t) * u = (Real.pi * u) * (1 / (C * t)) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ hs0 hCt, one_mul]
          linarith
        exact H.trans (hstep1.trans hstep2))
    simpa [zero_mul, zero_add] using hB
  -- Auxiliary inert prime R in (q^4, q^5] works as soon as h * 28 * t <= s (true in BOTH branches!):
  have h28 : (h : ℝ) * 28 * t ≤ s := by
    rcases hbound with ⟨_, h1⟩ | h2
    · exact h1
    · have : (0 : ℝ) ≤ (h : ℝ) * t := by positivity
      linarith
  have hlogpow (j : ℕ) : Real.log ((q ^ j : ℕ) : ℝ) = (j : ℝ) * t := by
    rw [Nat.cast_pow, Real.log_pow]
  have h45R : ((q ^ 4 : ℕ) : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) := by exact_mod_cast hq45
  have hSaux := habel_of_C (C := 28) (by norm_num) h28 (by linarith) h45R
  rw [Nat.floor_natCast, Nat.floor_natCast, hlogpow, hlogpow] at hSaux
  have h45_cast : ((4 : ℕ) : ℝ) = 4 ∧ ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h45_cast.1, h45_cast.2] at hSaux
  have hSaux_lt : splitInterval D (q ^ 4) (q ^ 5) < t - 23 / 6 := by
    have hcoeff : Real.pi / (28 * t) ≤ 3.1416 / (28 * t) :=
      div_le_div_of_nonneg_right hpi.le (by positivity)
    have hpos : 0 ≤ 4 * t + ((5 * t) ^ 2 - (4 * t) ^ 2) / 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hpos
    have hsimp : 3.1416 / (28 * t) * (4 * t + ((5 * t) ^ 2 - (4 * t) ^ 2) / 2) =
        3.1416 / 28 * (4 + 9 / 2 * t) := by field_simp; ring
    linarith
  have h2q : 2 ≤ q ^ 4 := by omega
  have hA : 5 * t - 7 / 3 < total (q ^ 5) := by
    have h := (A004432Det.Primes.lemmaTwoA (q ^ 5) (h2q.trans hq45)).1
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hB : total (q ^ 4) < 4 * t + 3 / 2 := by
    have h := (A004432Det.Primes.lemmaTwoA (q ^ 4) h2q).2
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hgap : splitInterval D (q ^ 4) (q ^ 5) < total (q ^ 5) - total (q ^ 4) := by linarith only [hSaux_lt, hA, hB]
  obtain ⟨R, hRp, hRi, hRlo, hRhi⟩ :
      ∃ R, R.Prime ∧ Inert D R ∧ q ^ 4 < R ∧ R ≤ q ^ 5 := by
    by_contra hno
    have hfull := full_interval_of_no_inert hD0 (hDq.trans hq4) h2q hno
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := Real.log (R : ℝ)
  let I := inertMass D R
  let L := ⌊s / 2⌋₊
  let S := splitInterval D L R
  have hRlow : 4096 ≤ R := by
    have hq_ge : 4096 ≤ q := by dsimp [q]; omega
    exact le_trans hq_ge (le_trans hq4 hRlo.le)
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q ^ 4 : ℕ) : ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0 < ((q ^ 4 : ℕ) : ℝ) by
    exact_mod_cast hD0.trans_le (hDq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) by exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4 * t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5 * t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hpR := A004432Det.Primes.lemmaTwoA R (by omega)
  have hwidth : (R : ℝ) ≤ 16 * ((R / 12 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 16 * (R / 12) by omega)
  have herr := determinant_errors_half (show (4096 : ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total D R).trans hpR.2.le)
  have hdet : I - I / (2 * ((R / 12 : ℕ) : ℝ)) - 79 / 18 ≤
      9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 6 * y / R := by
    have hmass : A004432Det.Iinert (4 * D) R = I := by
      change inertMass ((4 * D) / 4) R = inertMass D R
      rw [show (4 * D) / 4 = D by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ D) hRp hRi hRlo hRhi
    rw [hmass] at bound
    simpa [y, t, q, A004432Det.Sof] using bound
  -- Zero small split primes below L:
  have hsmall_empty : (Icc 0 L).filter (Split D) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hs
    obtain ⟨hpr, ho, ht'⟩ := split_to_int hs
    have hpL : p ≤ L := (Finset.mem_Icc.mp hp).2
    have hpR' : (p : ℝ) ≤ s / 2 :=
      (show (p : ℝ) ≤ (L : ℝ) by exact_mod_cast hpL).trans (Nat.floor_le (by positivity))
    have h4leR : (4 : ℝ) * (p : ℝ) ^ 2 ≤ (D : ℝ) := by
      have hsq : (2 * (p : ℝ)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [Real.sq_sqrt hDR.le] at hsq
      linarith
    have h4leN : 4 * p ^ 2 ≤ D := by exact_mod_cast h4leR
    have h4ne : 4 * p ^ 2 ≠ D := by
      intro heq
      obtain ⟨u, hnd, hd'⟩ := ht'
      have hpn : (p : ℤ) ∣ (D : ℤ) := by
        rw [← heq]; push_cast; exact ⟨4 * (p : ℤ), by ring⟩
      have hpu2 : (p : ℤ) ∣ u ^ 2 := by
        have := dvd_sub hd' hpn; simpa using this
      exact hnd ((Int.prime_iff_natAbs_prime.mpr (by simpa using hpr)).dvd_of_dvd_pow hpu2)
    exact hno_small p hpr ho (lt_of_le_of_ne h4leN h4ne) ht'
  have htotal_decomp : total R ≤ I + S +
      ∑ p ∈ (Nat.primesLE R).filter (fun p => ¬ Inert D p ∧ ¬ Split D p), weight p := by
    let P := Nat.primesLE R
    have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert D), weight p) +
        (∑ p ∈ P.filter (Split D), weight p) + (∑ p ∈ P.filter (fun p => ¬ Inert D p ∧ ¬ Split D p), weight p) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p _
      have hw : 0 ≤ weight p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      by_cases hi : Inert D p <;> by_cases hs : Split D p <;> simp [hi, hs, hw]
    have hsplit_sub : P.filter (Split D) ⊆ (Ioc L R).filter (Split D) := by
      intro p hp
      simp only [P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc] at hp ⊢
      by_cases hL : L < p
      · exact ⟨⟨hL, hp.1.1⟩, hp.2⟩
      · exfalso
        have hmem : p ∈ (Icc 0 L).filter (Split D) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hp.2⟩
        rw [hsmall_empty] at hmem
        exact Finset.notMem_empty p hmem
    have hsplit_le : (∑ p ∈ P.filter (Split D), weight p) ≤ S := by
      change (∑ p ∈ P.filter (Split D), weight p) ≤ splitInterval D L R
      rw [split_interval_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsplit_sub fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hIeq : (∑ p ∈ P.filter (Inert D), weight p) = I := rfl
    have hteq : (∑ p ∈ P, weight p) = total R := rfl
    rw [hIeq, hteq] at hcover
    linarith only [hcover, hsplit_le]
  -- Bound log(s/2) cleanly: 0.4 * t <= log(s/2) <= t / 2
  have hlogs_eq : Real.log (s / 2) = t / 2 - 2 * Real.log 2 := by
    dsimp [t, q, s]
    have hmul : ((4 * D : ℕ) : ℝ) = (4 : ℝ) * (D : ℝ) := by push_cast; ring
    rw [hmul, Real.log_mul (by norm_num) hDR.ne', Real.log_div hs0.ne' (by norm_num),
        Real.log_sqrt hDR.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hlogs_lo : 0.4 * t ≤ Real.log (s / 2) := by linarith
  have hlogs_hi : Real.log (s / 2) ≤ t / 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  -- Concave quadratic chord bound on [4t, 5t]: y^2 <= (9y - 20t)*t
  have hchord : y ^ 2 ≤ (9 * y - 20 * t) * t := by nlinarith
  have hnum_ub : Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2 ≤
      t / 2 + ((9 * y - 20 * t) * t - (0.4 * t) ^ 2) / 2 := by
    have hsq_lo : (0.4 * t) ^ 2 ≤ Real.log (s / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogs_lo 2
    linarith
  have hsplit_of_C : ∀ {C : ℝ}, 0 < C → (h : ℝ) * C * t ≤ s →
      S ≤ (3.1416 / C) * (1 / 2 + (9 * y - 20.16 * t) / 2) := by
    intro C hC hCs
    have hSc := habel_of_C hC hCs (le_refl _) (show s / 2 ≤ (R : ℝ) by linarith)
    rw [Nat.floor_natCast] at hSc
    have hnonneg : 0 ≤ Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2 := by
      have : Real.log (s / 2) ^ 2 ≤ y ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    have hcoeff : Real.pi / (C * t) ≤ 3.1416 / (C * t) :=
      div_le_div_of_nonneg_right hpi.le (by positivity)
    have h1 : S ≤ 3.1416 / (C * t) * (t / 2 + ((9 * y - 20 * t) * t - (0.4 * t) ^ 2) / 2) := by
      calc S ≤ Real.pi / (C * t) * (Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2) := hSc
        _ ≤ 3.1416 / (C * t) * (Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right hcoeff hnonneg
        _ ≤ 3.1416 / (C * t) * (t / 2 + ((9 * y - 20 * t) * t - (0.4 * t) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left hnum_ub (by positivity)
    have hsimp : 3.1416 / (C * t) * (t / 2 + ((9 * y - 20 * t) * t - (0.4 * t) ^ 2) / 2) =
        (3.1416 / C) * (1 / 2 + (9 * y - 20.16 * t) / 2) := by field_simp; ring
    linarith
  have hpR1 : y - 7 / 3 < total R := hpR.1
  rcases hbound with ⟨hr11, hC28⟩ | hC32
  · have hS28 := hsplit_of_C (C := 28) (by norm_num) hC28
    have hW := exceptional_weight_small_omega (R := R) hD0 hr11
    linarith only [hpR1, htotal_decomp, hdet, herr, hW, hS28, hyhi, ht, hlog2]
  · have hS32 := hsplit_of_C (C := 32) (by norm_num) hC32
    have hW := exceptional_weight hD0 R
    change (∑ p ∈ (Nat.primesLE R).filter (fun p => ¬ Inert D p ∧ ¬ Split D p), weight p) ≤ Real.log (D : ℝ) / 4 + 1 at hW
    have hlogD : Real.log (D : ℝ) ≤ t := Real.log_le_log hDR hDqR
    linarith only [hpR1, htotal_decomp, hdet, herr, hW, hlogD, hS32, hyhi, ht, hlog2]

end A003171DetBridge

namespace A003171Sieve

private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq

private def ValidRow (d : SieveRow) : Prop :=
  d.p.Prime ∧ d.p ≠ 2 ∧ 131072 + d.p ≤ d.p * 2 ^ d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val ^ 2 + r.val) % d.p = 0

private instance (d : SieveRow) : Decidable (ValidRow d) := by unfold ValidRow; infer_instance

private lemma int_split_of_bit {n : ℕ} {d : SieveRow} (h : ValidRow d)
    (hbit : d.mask.testBit (n % d.p) = false) :
    d.p.Prime ∧ d.p ≠ 2 ∧ ∃ t : ℤ, ¬ (d.p : ℤ) ∣ t ∧ (d.p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, _, hr⟩ := h
  obtain ⟨t, ht0, he⟩ := hr ⟨n % d.p, Nat.mod_lt _ hp.pos⟩ hbit
  refine ⟨hp, ho, (t.val : ℤ), ?_, ?_⟩
  · intro hd
    have hd' : d.p ∣ t.val := by exact_mod_cast hd
    exact (not_le_of_gt t.isLt) (Nat.le_of_dvd ht0 hd')
  · have hmod : (t.val ^ 2 + n) % d.p = 0 := by
      have : (t.val ^ 2 + n) % d.p = (t.val ^ 2 + n % d.p) % d.p := by
        simp [Nat.add_mod]
      rw [this, he]
    exact_mod_cast Nat.dvd_of_mod_eq_zero hmod

private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k + 1 =>
    let old := tile p mask k
    old ||| (old <<< (p * 2 ^ k))

private abbrev tile_keeps (p mask k i : ℕ) (hi : i < p * 2 ^ k)
    (hbit : mask.testBit (i % p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile, Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p * 2 ^ k
    have he : p * 2 ^ (k + 1) = t + t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i - t) % p = i % p := by
        calc
          _ = ((i - t) + p * 2 ^ k) % p := by simp [Nat.add_mod]
          _ = i % p := congrArg (fun a => a % p) (Nat.sub_add_cancel hle)
      have hx := ih (i - t) (by change i - t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]

-- =========================================================================
-- Part 1: 1-bitset sieve on (7392, 1,652,555,776) using 34 primes 3..149
-- =========================================================================

private def rows34 : List SieveRow := [
  ⟨3, 16, 3⟩,
  ⟨5, 15, 13⟩,
  ⟨7, 15, 23⟩,
  ⟨11, 14, 571⟩,
  ⟨13, 14, 2533⟩,
  ⟨17, 13, 23785⟩,
  ⟨19, 13, 199411⟩,
  ⟨23, 13, 340831⟩,
  ⟨29, 13, 204397837⟩,
  ⟨31, 13, 303908791⟩,
  ⟨37, 12, 41370444133⟩,
  ⟨41, 12, 328519579849⟩,
  ⟨43, 12, 3678700564051⟩,
  ⟨47, 12, 4626135339999⟩,
  ⟨53, 12, 3697175711994157⟩,
  ⟨59, 12, 156326468341437115⟩,
  ⟨61, 12, 642916798280633797⟩,
  ⟨67, 11, 61808106872519771731⟩,
  ⟨71, 11, 20052041432995567487⟩,
  ⟨73, 11, 384875580742593342625⟩,
  ⟨79, 11, 89932533647391829339959⟩,
  ⟨83, 11, 2911111237809585785085595⟩,
  ⟨89, 11, 92163013807473543562719433⟩,
  ⟨97, 11, 6380052750319376475725948065⟩,
  ⟨101, 11, 984868415575749434490170416525⟩,
  ⟨103, 11, 1760368345969468176824550810519⟩,
  ⟨107, 11, 50079290986288516948354744811035⟩,
  ⟨109, 11, 176014145500707040523653282164037⟩,
  ⟨113, 11, 1797644397492755318821822240789609⟩,
  ⟨127, 11, 30790515292689894969866990722818747159⟩,
  ⟨131, 10, 736595995152387833549853625256200223419⟩,
  ⟨137, 10, 30179077125861480759279369339831925617769⟩,
  ⟨139, 10, 264983527547230301571683161851591864167155⟩,
  ⟨149, 10, 271771707175801987860979625893642796133580045⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev rows34_cert : rows34.all (fun d => decide (ValidRow d)) = true := by decide +kernel

set_option maxRecDepth 100000 in
private abbrev rows34_lt131072 : rows34.all (fun d => decide (4 * d.p ^ 2 < 131072)) = true := by
  decide +kernel

private abbrev row34_valid (d : SieveRow) (hd : d ∈ rows34) : ValidRow d :=
  of_decide_eq_true ((List.all_eq_true.mp rows34_cert) d hd)

private def step1 (base : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | (p, tmask) :: rest, s =>
    if s = 0 then 0 else step1 base rest (s &&& (tmask >>> (base % p)))

private def tiledRows (ds : List SieveRow) : List (ℕ × ℕ) :=
  ds.map fun d => (d.p, tile d.p d.mask d.depth)

private lemma step1_keeps (base k : ℕ) (hk : k < 131072) :
    ∀ (ds : List SieveRow),
      (∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base) →
      (∀ d ∈ ds, d.mask.testBit ((base + k) % d.p) = true) →
      ∀ s : ℕ, s.testBit k = true → (step1 base (tiledRows ds) s).testBit k = true := by
  intro ds
  induction ds with
  | nil =>
    intro _ _ s hs
    exact hs
  | cons d rest ih =>
    intro hv hbits s hs
    have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
    simp only [tiledRows, List.map_cons, step1, if_neg hs_ne]
    obtain ⟨hd, _⟩ := hv d (by simp)
    have hbit := hbits d (by simp)
    have hK : (tile d.p d.mask d.depth >>> (base % d.p)).testBit k = true := by
      have hmod : (base % d.p + k) % d.p = (base + k) % d.p := by simp [Nat.add_mod]
      have hlt := Nat.mod_lt base hd.1.pos
      have hwidth := hd.2.2.1
      have ht := tile_keeps d.p d.mask d.depth (base % d.p + k) (by omega) (by rw [hmod]; exact hbit)
      simpa [Nat.testBit_shiftRight] using ht
    exact ih (fun x hx => hv x (by simp [hx])) (fun x hx => hbits x (by simp [hx]))
      (s &&& (tile d.p d.mask d.depth >>> (base % d.p))) (by simp [hs, hK])

private def maskMod03 (base width : ℕ) : ℕ :=
  (tile 4 9 16 >>> (base % 4)) &&& (2 ^ width - 1)

private lemma maskMod03_bit {base width k : ℕ} (hk : k < width) (hw : width ≤ 131072)
    (h03 : (base + k) % 4 = 0 ∨ (base + k) % 4 = 3) :
    (maskMod03 base width).testBit k = true := by
  have hb4 : (9 : ℕ).testBit ((base + k) % 4) = true := by
    rcases h03 with h | h <;> (rw [h]; decide)
  have hmod : (base % 4 + k) % 4 = (base + k) % 4 := by simp [Nat.add_mod]
  have hlt : base % 4 < 4 := Nat.mod_lt _ (by decide)
  have ht := tile_keeps 4 9 16 (base % 4 + k) (by omega) (by rw [hmod]; exact hb4)
  simp [maskMod03, Nat.testBit_shiftRight, ht, hk]

private def band1OK (base width cnt : ℕ) : Prop :=
  width ≤ 131072 ∧
  ((rows34.take cnt).all (fun d => decide (4 * d.p ^ 2 < base)) = true) ∧
  let m := maskMod03 base width
  step1 base (tiledRows (rows34.take cnt)) m = 0

private instance (base width cnt : ℕ) : Decidable (band1OK base width cnt) := by
  unfold band1OK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev bands3171_cert :
    band1OK 7393 207 12 ∧ band1OK 7600 1400 13 ∧ band1OK 9000 3000 14 ∧
    band1OK 12000 3000 15 ∧ band1OK 15000 5000 17 ∧ band1OK 20000 15000 18 ∧
    band1OK 35000 30000 23 ∧ band1OK 65000 66072 30 := by
  decide +kernel

private def chunk3171 (b : ℕ) : Bool :=
  let tds := tiledRows rows34
  let m := (tile 4 9 16) &&& (2 ^ 131072 - 1)
  (List.range 64).all fun k =>
    let j := b * 64 + k
    if j = 0 then true else step1 (j * 131072) tds m == 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem high3171_cert0 (b : Fin 50) : chunk3171 b.val = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem high3171_cert1 (b : Fin 50) : chunk3171 (50 + b.val) = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem high3171_cert2 (b : Fin 50) : chunk3171 (100 + b.val) = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem high3171_cert3 (b : Fin 47) : chunk3171 (150 + b.val) = true := by
  fin_cases b <;> decide +kernel

private theorem high3171_cert (b : Fin 197) : chunk3171 b.val = true := by
  by_cases h0 : b.val < 50
  · exact high3171_cert0 ⟨b.val, h0⟩
  by_cases h1 : b.val < 100
  · simpa [show 50 + (b.val - 50) = b.val by omega] using high3171_cert1 ⟨b.val - 50, by omega⟩
  by_cases h2 : b.val < 150
  · simpa [show 100 + (b.val - 100) = b.val by omega] using high3171_cert2 ⟨b.val - 100, by omega⟩
  · simpa [show 150 + (b.val - 150) = b.val by omega] using high3171_cert3 ⟨b.val - 150, by omega⟩

private lemma band1_apply {base width cnt D : ℕ} (hb : band1OK base width cnt)
    (hlo : base ≤ D) (hhi : D < base + width) (h03 : D % 4 = 0 ∨ D % 4 = 3)
    (hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < D →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (D : ℤ))) : False := by
  obtain ⟨hw, hall, hzero⟩ := hb
  let ds := rows34.take cnt
  have hvalid : ∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base := fun d hd =>
    ⟨row34_valid d (List.mem_of_mem_take hd), of_decide_eq_true ((List.all_eq_true.mp hall) d hd)⟩
  let k := D - base
  have hbk : base + k = D := by omega
  have hbits : ∀ d ∈ ds, d.mask.testBit ((base + k) % d.p) = true := by
    intro d hd
    rw [hbk]
    cases hb' : d.mask.testBit (D % d.p) with
    | true => rfl
    | false =>
      obtain ⟨hvd, h4b⟩ := hvalid d hd
      obtain ⟨hp, ho, ht⟩ := int_split_of_bit hvd hb'
      exact absurd ht (hno d.p hp ho (by omega))
  have hm := maskMod03_bit (show k < width by omega) hw (by rw [hbk]; exact h03)
  have hk := step1_keeps base k (by omega) ds hvalid hbits (maskMod03 base width) hm
  dsimp only [ds] at hk
  dsimp only at hzero
  rw [hzero] at hk
  exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk)

theorem low_range_false {D : ℕ} (hgt : 7392 < D) (hlt : D < 1652555776)
    (h03 : D % 4 = 0 ∨ D % 4 = 3)
    (hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < D →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (D : ℤ))) : False := by
  by_cases hmid : D < 131072
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bands3171_cert
    by_cases h1 : D < 7600
    · exact band1_apply b1 (by omega) h1 h03 hno
    by_cases h2 : D < 9000
    · exact band1_apply b2 (by omega) h2 h03 hno
    by_cases h3 : D < 12000
    · exact band1_apply b3 (by omega) h3 h03 hno
    by_cases h4 : D < 15000
    · exact band1_apply b4 (by omega) h4 h03 hno
    by_cases h5 : D < 20000
    · exact band1_apply b5 (by omega) h5 h03 hno
    by_cases h6 : D < 35000
    · exact band1_apply b6 (by omega) h6 h03 hno
    by_cases h7 : D < 65000
    · exact band1_apply b7 (by omega) h7 h03 hno
    exact band1_apply b8 (by omega) hmid h03 hno
  · let j := D / 131072
    let k := D % 131072
    have hk : k < 131072 := Nat.mod_lt _ (by decide)
    have hjk : j * 131072 + k = D := by dsimp [j, k]; omega
    have hj0 : 0 < j := by dsimp [j]; omega
    have hj : j < 197 * 64 := by dsimp [j]; omega
    have hbase4 : (j * 131072) % 4 = 0 := by omega
    have hm : ((tile 4 9 16) &&& (2 ^ 131072 - 1)).testBit k = true := by
      have hm' := maskMod03_bit (base := j * 131072) (width := 131072) hk (le_refl _) (by rw [hjk]; exact h03)
      simpa only [maskMod03, hbase4, Nat.shiftRight_zero] using hm'
    have hchunk := high3171_cert ⟨j / 64, by omega⟩
    dsimp only [chunk3171] at hchunk
    have hmem : j % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hall := (List.all_eq_true.mp hchunk) (j % 64) hmem
    have hjeq : j / 64 * 64 + j % 64 = j := by omega
    rw [hjeq, if_neg (show j ≠ 0 by omega), beq_iff_eq] at hall
    have hvalid : ∀ d ∈ rows34, ValidRow d ∧ 4 * d.p ^ 2 < j * 131072 := by
      intro d hd
      have h4 := of_decide_eq_true ((List.all_eq_true.mp rows34_lt131072) d hd)
      exact ⟨row34_valid d hd, by omega⟩
    have hbits : ∀ d ∈ rows34, d.mask.testBit ((j * 131072 + k) % d.p) = true := by
      intro d hd
      rw [hjk]
      cases hb' : d.mask.testBit (D % d.p) with
      | true => rfl
      | false =>
        obtain ⟨hvd, h4b⟩ := hvalid d hd
        obtain ⟨hp, ho, ht⟩ := int_split_of_bit hvd hb'
        exact absurd ht (hno d.p hp ho (by omega))
    have hk' := step1_keeps (j * 131072) k hk rows34 hvalid hbits ((tile 4 9 16) &&& (2 ^ 131072 - 1)) hm
    rw [hall] at hk'
    exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')

-- =========================================================================
-- Part 2: QR/NQR bitwise prefix DFS on [1,652,555,776, 673,466,310,150]
-- =========================================================================

private structure QRRow where
  p : ℕ
  depth : ℕ
  mqr : ℕ
  mnqr : ℕ
  deriving DecidableEq

private def ValidQRRow (d : QRRow) : Prop :=
  d.p.Prime ∧ d.p ≠ 2 ∧ 4 * d.p ^ 2 < 1652555776 ∧ 512 + d.p ≤ d.p * 2 ^ d.depth ∧
  (∀ r : Fin d.p, d.mqr.testBit r.val = false ↔ (0 < r.val ∧ ∃ t : Fin d.p, (t.val ^ 2) % d.p = r.val)) ∧
  (∀ r : Fin d.p, d.mnqr.testBit r.val = false ↔ (0 < r.val ∧ d.mqr.testBit r.val = true))

private instance (d : QRRow) : Decidable (ValidQRRow d) := by unfold ValidQRRow; infer_instance

private def qrRows25 : List QRRow := [
  ⟨3, 8, 5, 3⟩,
  ⟨5, 7, 13, 19⟩,
  ⟨7, 7, 105, 23⟩,
  ⟨11, 6, 1477, 571⟩,
  ⟨13, 6, 2533, 5659⟩,
  ⟨17, 5, 23785, 107287⟩,
  ⟨19, 5, 324877, 199411⟩,
  ⟨23, 5, 8047777, 340831⟩,
  ⟨29, 5, 204397837, 332473075⟩,
  ⟨31, 5, 1843574857, 303908791⟩,
  ⟨37, 4, 41370444133, 96068509339⟩,
  ⟨41, 4, 328519579849, 1870503675703⟩,
  ⟨43, 4, 5117392458157, 3678700564051⟩,
  ⟨47, 4, 136111353015329, 4626135339999⟩,
  ⟨53, 4, 3697175711994157, 5310023542746835⟩,
  ⟨59, 4, 420134283961986373, 156326468341437115⟩,
  ⟨61, 4, 642916798280633797, 1662926210933060155⟩,
  ⟨67, 4, 85765845717156641197, 61808106872519771731⟩,
  ⟨71, 4, 2341131200001827039361, 20052041432995567487⟩,
  ⟨73, 4, 384875580742593342625, 9059857384996697084767⟩,
  ⟨79, 3, 514530376159922758013129, 89932533647391829339959⟩,
  ⟨83, 3, 6760295319107447612563813, 2911111237809585785085595⟩,
  ⟨89, 3, 92163013807473543562719433, 526807005835216593886842679⟩,
  ⟨97, 3, 6380052750319376475725948065, 152076272278209298711361952607⟩,
  ⟨101, 3, 984868415575749434490170416525, 1550432784880709368503235994227⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev qrRows25_cert : qrRows25.all (fun d => decide (ValidQRRow d)) = true := by
  decide +kernel

private abbrev qrRow_valid (d : QRRow) (hd : d ∈ qrRows25) : ValidQRRow d :=
  of_decide_eq_true ((List.all_eq_true.mp qrRows25_cert) d hd)

private lemma int_split_of_qr_bit {L q : ℕ} {d : QRRow} (h : ValidQRRow d)
    (hL : L % d.p ≠ 0)
    (hbit : (if d.mqr.testBit (d.p - L % d.p) = false then d.mqr else d.mnqr).testBit (q % d.p) = false) :
    d.p.Prime ∧ d.p ≠ 2 ∧ 4 * d.p ^ 2 < 1652555776 ∧
      ∃ t : ℤ, ¬ (d.p : ℤ) ∣ t ∧ (d.p : ℤ) ∣ t ^ 2 + ((L * q : ℕ) : ℤ) := by
  obtain ⟨hp, ho, h4, _, hmqr, hmnqr⟩ := h
  have : Fact d.p.Prime := ⟨hp⟩
  let a : ℕ := d.p - L % d.p
  have ha_lt : a < d.p := by
    have := Nat.mod_lt L hp.pos
    dsimp [a]; omega
  have ha_pos : 0 < a := by
    have := Nat.mod_lt L hp.pos
    dsimp [a]; omega
  have ha_mod : (a : ZMod d.p) = -(L : ZMod d.p) := by
    have h1 : a + L % d.p = d.p := by have := Nat.mod_lt L hp.pos; dsimp [a]; omega
    have h2 : ((a + L % d.p : ℕ) : ZMod d.p) = 0 := by rw [h1, ZMod.natCast_self]
    have h3 : ((L % d.p : ℕ) : ZMod d.p) = (L : ZMod d.p) := ZMod.natCast_mod L d.p
    push_cast at h2
    rw [h3] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have ha_nz : (a : ZMod d.p) ≠ 0 := by
    intro hz
    have := (ZMod.natCast_eq_zero_iff a d.p).mp hz
    exact absurd (Nat.le_of_dvd ha_pos this) (not_le_of_gt ha_lt)
  have hsq_prod : ∃ u : ZMod d.p, u ≠ 0 ∧ u ^ 2 = (a : ZMod d.p) * (q : ZMod d.p) := by
    cases hLbit : d.mqr.testBit a with
    | false =>
      have hbit' : d.mqr.testBit (q % d.p) = false := by
        simpa only [a, hLbit, ↓reduceIte] using hbit
      obtain ⟨_, t1, ht1⟩ := (hmqr ⟨a, ha_lt⟩).mp hLbit
      obtain ⟨hqpos, t2, ht2⟩ := (hmqr ⟨q % d.p, Nat.mod_lt _ hp.pos⟩).mp hbit'
      dsimp only at hqpos
      have ht1Z : ((t1.val : ZMod d.p) ^ 2) = (a : ZMod d.p) := by
        have h' : ((t1.val ^ 2 % d.p : ℕ) : ZMod d.p) = (a : ZMod d.p) := by rw [ht1]
        rw [ZMod.natCast_mod] at h'
        simpa using h'
      have ht2Z : ((t2.val : ZMod d.p) ^ 2) = (q : ZMod d.p) := by
        have h' : ((t2.val ^ 2 % d.p : ℕ) : ZMod d.p) = ((q % d.p : ℕ) : ZMod d.p) := by rw [ht2]
        rw [ZMod.natCast_mod, ZMod.natCast_mod] at h'
        simpa using h'
      have hq_nz : (q : ZMod d.p) ≠ 0 := by
        intro hz
        have := (ZMod.natCast_eq_zero_iff q d.p).mp hz
        exact absurd (Nat.mod_eq_zero_of_dvd this) (by omega)
      refine ⟨(t1.val : ZMod d.p) * (t2.val : ZMod d.p), ?_, ?_⟩
      · intro h0
        have : ((t1.val : ZMod d.p) * (t2.val : ZMod d.p)) ^ 2 = 0 := by rw [h0]; ring
        rw [mul_pow, ht1Z, ht2Z] at this
        exact mul_ne_zero ha_nz hq_nz this
      · rw [mul_pow, ht1Z, ht2Z]
    | true =>
      have hbit' : d.mnqr.testBit (q % d.p) = false := by
        simpa only [a, hLbit, Bool.true_eq_false, ↓reduceIte] using hbit
      obtain ⟨hqpos, hqmqr⟩ := (hmnqr ⟨q % d.p, Nat.mod_lt _ hp.pos⟩).mp hbit'
      dsimp only at hqpos hqmqr
      have hq_nz : (q : ZMod d.p) ≠ 0 := by
        intro hz
        have := (ZMod.natCast_eq_zero_iff q d.p).mp hz
        exact absurd (Nat.mod_eq_zero_of_dvd this) (by omega)
      have hnot_sq : ∀ x : ℕ, x < d.p → 0 < x → d.mqr.testBit x = true → ¬ IsSquare (x : ZMod d.p) := by
        intro x hxlt hxpos hxbit ⟨r, hr⟩
        have hr_eq : (r.val ^ 2) % d.p = x := by
          have hz : ((r.val ^ 2 : ℕ) : ZMod d.p) = (x : ZMod d.p) := by
            push_cast; rw [ZMod.natCast_zmod_val, sq, ← hr]
          have hmod := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxlt] at hmod
          exact hmod
        have hfalse := (hmqr ⟨x, hxlt⟩).mpr ⟨hxpos, ⟨r.val, r.val_lt⟩, hr_eq⟩
        rw [hxbit] at hfalse
        exact Bool.noConfusion hfalse
      have ha_nsq : ¬ IsSquare ((a : ℤ) : ZMod d.p) := by
        simpa using hnot_sq a ha_lt ha_pos hLbit
      have hq_nsq : ¬ IsSquare (((q % d.p : ℕ) : ℤ) : ZMod d.p) := by
        simpa using hnot_sq (q % d.p) (Nat.mod_lt _ hp.pos) hqpos hqmqr
      have hla : legendreSym d.p (a : ℤ) = -1 :=
        (legendreSym.eq_neg_one_iff d.p).mpr ha_nsq
      have hlq : legendreSym d.p ((q % d.p : ℕ) : ℤ) = -1 :=
        (legendreSym.eq_neg_one_iff d.p).mpr hq_nsq
      have hlprod : legendreSym d.p ((a : ℤ) * ((q % d.p : ℕ) : ℤ)) = 1 := by
        rw [legendreSym.mul, hla, hlq]; norm_num
      have hsqZ : IsSquare (((a : ℤ) * ((q % d.p : ℕ) : ℤ) : ℤ) : ZMod d.p) :=
        (legendreSym.eq_one_iff d.p (by
          push_cast; exact mul_ne_zero ha_nz hq_nz)).mp hlprod
      obtain ⟨u, hu⟩ := hsqZ
      push_cast at hu
      refine ⟨u, ?_, by rw [sq, ← hu]⟩
      intro h0
      rw [h0, mul_zero] at hu
      exact mul_ne_zero ha_nz hq_nz hu
  obtain ⟨u, hu0, husq⟩ := hsq_prod
  rw [ha_mod, neg_mul] at husq
  refine ⟨hp, ho, h4, (u.val : ℤ), ?_, ?_⟩
  · intro hd
    have hz : ((u.val : ℤ) : ZMod d.p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    exact hu0 hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, husq, neg_add_cancel]

private def tiledQRRows (ds : List QRRow) : List (ℕ × ℕ × ℕ × ℕ) :=
  ds.map fun d => (d.p, d.mqr, tile d.p d.mqr d.depth, tile d.p d.mnqr d.depth)

private def stepQR (L qmin : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | (p, mqr, tqr, tnqr) :: rest, s =>
    if s = 0 then 0 else
    let rem := L % p
    if rem = 0 then stepQR L qmin rest s
    else
      let tmask := if mqr.testBit (p - rem) = false then tqr else tnqr
      stepQR L qmin rest (s &&& (tmask >>> (qmin % p)))

private lemma stepQR_keeps (L qmin k : ℕ) (hk : k < 512)
    (hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 1652555776 →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((L * (qmin + k) : ℕ) : ℤ))) :
    ∀ (ds : List QRRow), (∀ d ∈ ds, ValidQRRow d) →
      ∀ s : ℕ, s.testBit k = true → (stepQR L qmin (tiledQRRows ds) s).testBit k = true := by
  intro ds
  induction ds with
  | nil =>
    intro _ s hs; exact hs
  | cons d rest ih =>
    intro hv s hs
    have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
    simp only [tiledQRRows, List.map_cons, stepQR, if_neg hs_ne]
    by_cases hrem : L % d.p = 0
    · rw [if_pos hrem]
      exact ih (fun x hx => hv x (by simp [hx])) s hs
    · rw [if_neg hrem]
      have hd := hv d (by simp)
      have hbit : (if d.mqr.testBit (d.p - L % d.p) = false then d.mqr else d.mnqr).testBit ((qmin + k) % d.p) = true := by
        cases hb : (if d.mqr.testBit (d.p - L % d.p) = false then d.mqr else d.mnqr).testBit ((qmin + k) % d.p) with
        | true => rfl
        | false =>
          obtain ⟨hp, ho, h4, ht⟩ := int_split_of_qr_bit hd hrem hb
          exact absurd ht (hno d.p hp ho h4)
      have hK : ((if d.mqr.testBit (d.p - L % d.p) = false then tile d.p d.mqr d.depth else tile d.p d.mnqr d.depth) >>> (qmin % d.p)).testBit k = true := by
        have hmod : (qmin % d.p + k) % d.p = (qmin + k) % d.p := by simp [Nat.add_mod]
        have hlt := Nat.mod_lt qmin hd.1.pos
        have hwidth := hd.2.2.2.1
        split_ifs at hbit ⊢
        · have ht := tile_keeps d.p d.mqr d.depth (qmin % d.p + k) (by omega) (by rw [hmod]; exact hbit)
          simpa [Nat.testBit_shiftRight] using ht
        · have ht := tile_keeps d.p d.mnqr d.depth (qmin % d.p + k) (by omega) (by rw [hmod]; exact hbit)
          simpa [Nat.testBit_shiftRight] using ht
      exact ih (fun x hx => hv x (by simp [hx])) _ (by simp [hs, hK])

private def oddPrimes86 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449]

set_option maxRecDepth 100000 in
private abbrev oddPrimes86_complete :
    ∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → p ∈ oddPrimes86 := by decide +kernel

set_option maxRecDepth 100000 in
private abbrev oddPrimes86_pw : oddPrimes86.Pairwise (· < ·) := by decide +kernel

set_option maxRecDepth 100000 in
private abbrev oddPrimes86_gt2 : oddPrimes86.all (fun p => decide (2 < p)) = true := by decide +kernel

private def minTail : List ℕ → ℕ → ℕ
  | _, 0 => 1
  | [], _ + 1 => 0
  | p :: ps, k + 1 => p * minTail ps k

-- Key elementary comparison: if l is a suffix of oddPrimes86 (all odd primes up to 449 in order),
-- and qs is ANY strictly increasing list of odd primes all >= head(l), then minTail l qs.length <= qs.prod.
private lemma minTail_le_odd_prod :
    ∀ (l : List ℕ),
      l.Pairwise (· < ·) →
      (∀ x ∈ l, x ≤ 449) →
      (∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → (∀ a ∈ l, a ≤ p → p ∈ l)) →
      ∀ (qs : List ℕ),
        qs.Pairwise (· < ·) →
        (∀ q ∈ qs, q.Prime ∧ q ≠ 2) →
        (∀ a ∈ l.head?, ∀ q ∈ qs, a ≤ q) →
        minTail l qs.length ≤ qs.prod := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ qs _ _ _
    cases qs with
    | nil => simp [minTail]
    | cons _ _ => simp [minTail]
  | cons a rest ih =>
    intro hpw hle449 hcomp qs hqpw hqpr hge
    cases qs with
    | nil => simp [minTail]
    | cons q qrest =>
      simp only [List.length_cons, minTail, List.prod_cons]
      have haq : a ≤ q := hge a rfl q (by simp)
      have hpw_rest := (List.pairwise_cons.mp hpw).2
      have hqpw_rest := (List.pairwise_cons.mp hqpw).2
      have hle449_rest : ∀ x ∈ rest, x ≤ 449 := fun x hx => hle449 x (by simp [hx])
      have hcomp_rest : ∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → (∀ b ∈ rest, b ≤ p → p ∈ rest) := by
        intro p hp449 hpr ho b hb hbp
        have hab : a < b := (List.pairwise_cons.mp hpw).1 b hb
        have hmem : p ∈ a :: rest := hcomp p hp449 hpr ho a (by simp) (by omega)
        rcases List.mem_cons.mp hmem with rfl | hrest
        · omega
        · exact hrest
      have hge_rest : ∀ b ∈ rest.head?, ∀ r ∈ qrest, b ≤ r := by
        intro b hb r hr
        cases rest with
        | nil => simp at hb
        | cons b' rest' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst b'
          have hqr : q < r := (List.pairwise_cons.mp hqpw).1 r hr
          have hb449 : b ≤ 449 := hle449_rest b (by simp)
          by_contra! hlt
          have hr449 : r ≤ 449 := by omega
          have hr_pr := hqpr r (by simp [hr])
          have hr_mem : r ∈ a :: b :: rest' := hcomp r hr449 hr_pr.1 hr_pr.2 a (by simp) (by omega)
          rcases List.mem_cons.mp hr_mem with rfl | hr_rest
          · omega
          · rcases List.mem_cons.mp hr_rest with rfl | hr'
            · omega
            · have := (List.pairwise_cons.mp hpw_rest).1 r hr'
              omega
      exact Nat.mul_le_mul haq (ih hpw_rest hle449_rest hcomp_rest qrest hqpw_rest
        (fun x hx => hqpr x (by simp [hx])) hge_rest)

set_option maxRecDepth 100000 in
private abbrev oddPrimes86_le449 : oddPrimes86.all (fun p => decide (p ≤ 449)) = true := by decide +kernel

private def checkRangeSlices (tqr : List (ℕ × ℕ × ℕ × ℕ)) (L qmin qmax : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if qmax < qmin then true else
    let w := min 512 (qmax - qmin + 1)
    stepQR L qmin tqr (2 ^ w - 1) == 0 &&
    checkRangeSlices tqr L (qmin + 512) qmax fuel

private def checkRange (tqr : List (ℕ × ℕ × ℕ × ℕ)) (L qmin qmax : ℕ) : Bool :=
  if qmax < qmin then true else
  let width := qmax - qmin + 1
  if 16384 < width then false else
  checkRangeSlices tqr L qmin qmax 32

private def checkDFS (tqr : List (ℕ × ℕ × ℕ × ℕ)) (maxD : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, curL, lo_q =>
    let qmin := max lo_q ((1652555776 + curL - 1) / curL)
    let qmax := maxD / curL
    checkRange tqr curL qmin qmax
  | [], _ + 1, _, _ => true
  | p :: rest, rem + 1, curL, lo_q =>
    if maxD < curL * minTail (p :: rest) (rem + 2) then true
    else
      checkDFS tqr maxD rest rem (curL * p) (p + 2) &&
      checkDFS tqr maxD rest (rem + 1) curL lo_q

private def runWindow (mult r maxD : ℕ) : Bool :=
  let tqr := tiledQRRows qrRows25
  checkDFS tqr maxD oddPrimes86 (r - 1) mult 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_odd_8 : runWindow 1 8 7500000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_odd_9 : runWindow 1 9 34000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_odd_10 : runWindow 1 10 152000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4_7 : runWindow 4 7 7500000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4_8 : runWindow 4 8 34000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4_9 : runWindow 4 9 152000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4_10 : runWindow 4 10 676000000000 = true := by decide +kernel
private lemma checkRangeSlices_sound (L qmax : ℕ) :
    ∀ (fuel qmin q : ℕ),
      qmin ≤ q → q ≤ qmax → q < qmin + 512 * fuel →
      checkRangeSlices (tiledQRRows qrRows25) L qmin qmax fuel = true →
      (∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 1652555776 →
        ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((L * q : ℕ) : ℤ))) →
      False := by
  intro fuel
  induction fuel with
  | zero =>
    intro qmin q h1 _ h3 _ _
    omega
  | succ fuel ih =>
    intro qmin q h1 h2 h3 hchk hno
    dsimp only [checkRangeSlices] at hchk
    have hnotlt : ¬ qmax < qmin := by omega
    rw [if_neg hnotlt, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hstep, hrest⟩ := hchk
    by_cases hlt : q < qmin + 512
    · let k := q - qmin
      have hqk : qmin + k = q := by omega
      have hk_lt : k < min 512 (qmax - qmin + 1) := by omega
      have hk_bit : (2 ^ min 512 (qmax - qmin + 1) - 1).testBit k = true := by simp [hk_lt]
      have hk' := stepQR_keeps L qmin k (by omega) (by rw [hqk]; exact hno) qrRows25 qrRow_valid
        (2 ^ min 512 (qmax - qmin + 1) - 1) hk_bit
      rw [hstep] at hk'
      exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
    · exact ih (qmin + 512) q (by omega) h2 (by omega) hrest hno

private lemma checkRange_sound {L qmin qmax q : ℕ}
    (hqmin : qmin ≤ q) (hqmax : q ≤ qmax)
    (hchk : checkRange (tiledQRRows qrRows25) L qmin qmax = true)
    (hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 1652555776 →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((L * q : ℕ) : ℤ))) : False := by
  dsimp only [checkRange] at hchk
  have hnotlt : ¬ qmax < qmin := by omega
  rw [if_neg hnotlt] at hchk
  have hw : ¬ 16384 < qmax - qmin + 1 := by
    intro hbig
    rw [if_pos hbig] at hchk
    exact Bool.noConfusion hchk
  rw [if_neg hw] at hchk
  exact checkRangeSlices_sound L qmax 32 qmin q hqmin hqmax (by omega) hchk hno

private lemma checkDFS_sound (maxD : ℕ) :
    ∀ (l : List ℕ),
      l.Pairwise (· < ·) →
      (∀ x ∈ l, x ≤ 449) →
      (∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → (∀ a ∈ l, a ≤ p → p ∈ l)) →
      ∀ (rem curL lo_q : ℕ),
        0 < curL →
        checkDFS (tiledQRRows qrRows25) maxD l rem curL lo_q = true →
        ∀ (sub : List ℕ) (p_last q : ℕ),
          sub.Sublist l →
          sub.length = rem →
          (sub ++ [p_last]).Pairwise (· < ·) →
          (∀ x ∈ sub ++ [p_last], x.Prime ∧ x ≠ 2) →
          (∀ a ∈ l.head?, ∀ x ∈ sub ++ [p_last], a ≤ x) →
          lo_q ≤ p_last →
          p_last ≤ q →
          1652555776 ≤ curL * sub.prod * q →
          curL * sub.prod * q ≤ maxD →
          (∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 1652555776 →
            ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((curL * sub.prod * q : ℕ) : ℤ))) →
          False := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ rem curL lo_q hcur hchk sub p_last q hsub hlen _ _ _ hlo hpq hDlo hDhi hno
    cases hsub
    simp at hlen
    subst hlen
    simp only [List.prod_nil, mul_one] at hDlo hDhi hno
    dsimp only [checkDFS] at hchk
    have hqmin : max lo_q ((1652555776 + curL - 1) / curL) ≤ q := by
      apply max_le (le_trans hlo hpq)
      exact (Nat.div_le_iff_le_mul_add_pred hcur).mpr (by omega)
    have hqmax : q ≤ maxD / curL := Nat.le_div_iff_mul_le hcur |>.mpr (by rw [mul_comm]; exact hDhi)
    exact checkRange_sound hqmin hqmax hchk hno
  | cons a rest ih =>
    intro hpw hle449 hcomp rem curL lo_q hcur hchk sub p_last q hsub hlen hqpw hqpr hge hlo hpq hDlo hDhi hno
    cases rem with
    | zero =>
      have hsub_nil : sub = [] := List.eq_nil_of_length_eq_zero hlen
      subst hsub_nil
      simp only [List.prod_nil, mul_one] at hDlo hDhi hno
      dsimp only [checkDFS] at hchk
      have hqmin : max lo_q ((1652555776 + curL - 1) / curL) ≤ q := by
        apply max_le (le_trans hlo hpq)
        exact (Nat.div_le_iff_le_mul_add_pred hcur).mpr (by omega)
      have hqmax : q ≤ maxD / curL := Nat.le_div_iff_mul_le hcur |>.mpr (by rw [mul_comm]; exact hDhi)
      exact checkRange_sound hqmin hqmax hchk hno
    | succ rem' =>
      dsimp only [checkDFS] at hchk
      have hmin_le : minTail (a :: rest) (rem' + 2) ≤ (sub ++ [p_last]).prod := by
        have hlen_app : (sub ++ [p_last]).length = rem' + 2 := by simp [hlen]
        rw [← hlen_app]
        exact minTail_le_odd_prod (a :: rest) hpw hle449 hcomp (sub ++ [p_last]) hqpw hqpr hge
      have hprod_le : (sub ++ [p_last]).prod ≤ sub.prod * q := by
        rw [List.prod_append, List.prod_singleton]
        exact Nat.mul_le_mul_left _ hpq
      have hnot_prune : ¬ maxD < curL * minTail (a :: rest) (rem' + 2) := by
        have : curL * minTail (a :: rest) (rem' + 2) ≤ curL * sub.prod * q := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left curL (hmin_le.trans hprod_le)
        omega
      rw [if_neg hnot_prune, Bool.and_eq_true] at hchk
      obtain ⟨hchk1, hchk2⟩ := hchk
      have hpw_rest := (List.pairwise_cons.mp hpw).2
      have hle449_rest : ∀ x ∈ rest, x ≤ 449 := fun x hx => hle449 x (by simp [hx])
      have hcomp_rest : ∀ p : ℕ, p ≤ 449 → p.Prime → p ≠ 2 → (∀ b ∈ rest, b ≤ p → p ∈ rest) := by
        intro p hp449 hpr ho b hb hbp
        have hab : a < b := (List.pairwise_cons.mp hpw).1 b hb
        have hmem : p ∈ a :: rest := hcomp p hp449 hpr ho a (by simp) (by omega)
        rcases List.mem_cons.mp hmem with rfl | hrest
        · omega
        · exact hrest
      cases hsub with
      | cons _ hsub' =>
        have hge_rest : ∀ b ∈ rest.head?, ∀ x ∈ sub ++ [p_last], b ≤ x := by
          intro b hb x hx
          cases rest with
          | nil => simp at hb
          | cons b' rest' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst b'
            have hb449 : b ≤ 449 := hle449_rest b (by simp)
            have hax : a ≤ x := hge a rfl x hx
            have hane : a ≠ x := by
              rcases List.mem_append.mp hx with hxs | hxp
              · have hx_rest : x ∈ b :: rest' := hsub'.subset hxs
                have := (List.pairwise_cons.mp hpw).1 x hx_rest
                omega
              · simp only [List.mem_singleton] at hxp
                cases sub with
                | nil => simp at hlen
                | cons y ys =>
                  have hy_rest : y ∈ b :: rest' := hsub'.subset (by simp)
                  have hay : a < y := (List.pairwise_cons.mp hpw).1 y hy_rest
                  have hyp : y < p_last := (List.pairwise_cons.mp hqpw).1 p_last (by simp)
                  omega
            by_contra! hlt
            have hxpr := hqpr x hx
            have hx_mem : x ∈ a :: b :: rest' := hcomp x (by omega) hxpr.1 hxpr.2 a (by simp) hax
            rcases List.mem_cons.mp hx_mem with rfl | hx_rest
            · exact hane rfl
            · rcases List.mem_cons.mp hx_rest with rfl | hx'
              · omega
              · have := (List.pairwise_cons.mp hpw_rest).1 x hx'
                omega
        exact ih hpw_rest hle449_rest hcomp_rest (rem' + 1) curL lo_q hcur hchk2
          sub p_last q hsub' hlen hqpw hqpr hge_rest hlo hpq hDlo hDhi hno
      | cons_cons _ hsub' =>
        rename_i sub'
        have ha_pr := hqpr a (by simp)
        have ha_pos : 0 < a := ha_pr.1.pos
        have hlen' : sub'.length = rem' := by simpa using hlen
        have hqpw' : (sub' ++ [p_last]).Pairwise (· < ·) := (List.pairwise_cons.mp hqpw).2
        have hqpr' : ∀ x ∈ sub' ++ [p_last], x.Prime ∧ x ≠ 2 := fun x hx => hqpr x (by simp [hx])
        have ha_lt_p : a < p_last := (List.pairwise_cons.mp hqpw).1 p_last (by simp)
        have ha_odd : a % 2 = 1 := Nat.odd_iff.mp (ha_pr.1.odd_of_ne_two ha_pr.2)
        have hp_pr := hqpr p_last (by simp)
        have hp_odd : p_last % 2 = 1 := Nat.odd_iff.mp (hp_pr.1.odd_of_ne_two hp_pr.2)
        have hlo' : a + 2 ≤ p_last := by omega
        have hge_rest : ∀ b ∈ rest.head?, ∀ x ∈ sub' ++ [p_last], b ≤ x := by
          intro b hb x hx
          cases rest with
          | nil => simp at hb
          | cons b' rest' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst b'
            have hb449 : b ≤ 449 := hle449_rest b (by simp)
            have hax : a < x := (List.pairwise_cons.mp hqpw).1 x hx
            by_contra! hlt
            have hxpr := hqpr' x hx
            have hx_mem : x ∈ a :: b :: rest' := hcomp x (by omega) hxpr.1 hxpr.2 a (by simp) (by omega)
            rcases List.mem_cons.mp hx_mem with rfl | hx_rest
            · omega
            · rcases List.mem_cons.mp hx_rest with rfl | hx'
              · omega
              · have := (List.pairwise_cons.mp hpw_rest).1 x hx'
                omega
        have hmul_eq : curL * (a :: sub').prod * q = (curL * a) * sub'.prod * q := by
          rw [List.prod_cons]; ring
        rw [hmul_eq] at hDlo hDhi hno
        exact ih hpw_rest hle449_rest hcomp_rest rem' (curL * a) (a + 2) (Nat.mul_pos hcur ha_pos) hchk1
          sub' p_last q hsub' hlen' hqpw' hqpr' hge_rest hlo' hpq hDlo hDhi hno

private lemma sublist_of_sorted_subset {l s : List ℕ} (hl : l.Pairwise (· < ·)) (hs : s.Pairwise (· < ·))
    (hsub : ∀ x ∈ s, x ∈ l) : s.Sublist l := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => exact List.Sublist.slnil
    | cons x _ => exact absurd (hsub x (by simp)) (by simp)
  | cons a rest ih =>
    have hpw_rest := (List.pairwise_cons.mp hl).2
    cases s with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      have hxmem := hsub x (by simp)
      rcases List.mem_cons.mp hxmem with rfl | hxrest
      · apply List.Sublist.cons_cons
        apply ih hpw_rest (List.pairwise_cons.mp hs).2
        intro y hy
        have hxy : x < y := (List.pairwise_cons.mp hs).1 y hy
        rcases List.mem_cons.mp (hsub y (by simp [hy])) with rfl | hyr
        · omega
        · exact hyr
      · apply List.Sublist.cons
        apply ih hpw_rest hs
        intro y hy
        have hax : a < x := (List.pairwise_cons.mp hl).1 x hxrest
        have hxy : x ≤ y := by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_refl _
          · exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 y hy')
        rcases List.mem_cons.mp (hsub y hy) with rfl | hyr
        · omega
        · exact hyr

private lemma mult_odd_prod_dvd {mult D : ℕ} (hmult_dvd : mult ∣ D)
    (hmult_pow2 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult) :
    mult * (((Nat.primeFactors D).filter (· ≠ 2)).sort (· ≤ ·)).prod ∣ D := by
  let S := (Nat.primeFactors D).filter (· ≠ 2)
  let qs := S.sort (· ≤ ·)
  have hqmem : ∀ x, x ∈ qs ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hqpr : ∀ x ∈ qs, x.Prime ∧ x ≠ 2 ∧ x ∣ D := by
    intro x hx
    have hxS := Finset.mem_filter.mp ((hqmem x).mp hx)
    have hpf := Nat.mem_primeFactors.mp hxS.1
    exact ⟨hpf.1, hxS.2, hpf.2.1⟩
  have hcop_list : ∀ (y : ℕ) (l : List ℕ), (∀ z ∈ l, y.Coprime z) → y.Coprime l.prod := by
    intro y l
    induction l with
    | nil => intro _; simp
    | cons z zs ih =>
      intro hz
      rw [List.prod_cons]
      exact (hz z (by simp)).mul_right (ih fun w hw => hz w (by simp [hw]))
  have hcop_prod : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, x.Prime ∧ x ≠ 2 ∧ x ∣ D) → l.prod ∣ D := by
    intro l
    induction l with
    | nil => intro _ _; exact one_dvd D
    | cons x xs ih =>
      intro hnd hx
      obtain ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
      have hxd := (hx x (by simp)).2.2
      have hxsd := ih hxsnd (fun y hy => hx y (by simp [hy]))
      have hcop : Nat.Coprime x xs.prod := by
        apply hcop_list
        intro y hy
        have hxpr := (hx x (by simp)).1
        have hypr := (hx y (by simp [hy])).1
        exact (Nat.coprime_primes hxpr hypr).mpr (fun heq => hxnot (heq ▸ hy))
      rw [List.prod_cons]
      exact hcop.mul_dvd_of_dvd_of_dvd hxd hxsd
  have hqd : qs.prod ∣ D := hcop_prod qs (S.sort_nodup (· ≤ ·)) hqpr
  have hcop_m : Nat.Coprime mult qs.prod := by
    apply hcop_list
    intro x hx
    have hxpr := (hqpr x hx).1
    exact ((Nat.Prime.coprime_iff_not_dvd hxpr).mpr (hmult_pow2 x hxpr (hqpr x hx).2.1)).symm
  exact hcop_m.mul_dvd_of_dvd_of_dvd hmult_dvd hqd

private lemma pairwise_lt_of_le_nodup : ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | a :: as, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnd.1 (h ▸ hb)),
      pairwise_lt_of_le_nodup hle.2 hnd.2⟩

def primorialOdd (r : ℕ) : ℕ := minTail oddPrimes86 r

theorem mult_primorialOdd_le {mult r D : ℕ} (hDpos : 0 < D) (hmult_dvd : mult ∣ D)
    (hmult_pow2 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult)
    (hrcard : r ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card) :
    mult * primorialOdd r ≤ D := by
  let S := (Nat.primeFactors D).filter (· ≠ 2)
  let qs := S.sort (· ≤ ·)
  have hqlen : qs.length = S.card := by simp [qs, S]
  have hqpw : qs.Pairwise (· < ·) :=
    pairwise_lt_of_le_nodup (Finset.pairwise_sort S (· ≤ ·)) (S.sort_nodup (· ≤ ·))
  have hqpr : ∀ x ∈ qs, x.Prime ∧ x ≠ 2 := by
    intro x hx
    have hxS := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)
    exact ⟨(Nat.mem_primeFactors.mp hxS.1).1, hxS.2⟩
  have htake_len : (qs.take r).length = r := by
    dsimp only [S] at hqlen
    rw [List.length_take, hqlen]; omega
  have htake_pw : (qs.take r).Pairwise (· < ·) := hqpw.sublist (List.take_sublist r qs)
  have htake_pr : ∀ x ∈ qs.take r, x.Prime ∧ x ≠ 2 :=
    fun x hx => hqpr x (List.mem_of_mem_take hx)
  have htake_ge : ∀ a ∈ oddPrimes86.head?, ∀ x ∈ qs.take r, a ≤ x := by
    intro a ha x hx
    simp only [oddPrimes86, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
    subst ha
    have hxpr := htake_pr x hx
    have := hxpr.1.two_le; omega
  have hmin : primorialOdd r ≤ (qs.take r).prod := by
    unfold primorialOdd
    conv_lhs => rw [← htake_len]
    exact minTail_le_odd_prod oddPrimes86 oddPrimes86_pw
      (fun y hy => of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
      (fun p hp hpr ho _ _ _ => oddPrimes86_complete p hp hpr ho)
      (qs.take r) htake_pw htake_pr htake_ge
  have hprod_le : (qs.take r).prod ≤ qs.prod := by
    have hsp := List.take_append_drop r qs
    have hdrop_pos : 1 ≤ (qs.drop r).prod := by
      apply Nat.succ_le_of_lt
      apply List.prod_pos
      intro x hx
      exact (hqpr x (List.mem_of_mem_drop hx)).1.pos
    calc (qs.take r).prod = (qs.take r).prod * 1 := (mul_one _).symm
      _ ≤ (qs.take r).prod * (qs.drop r).prod := Nat.mul_le_mul_left _ hdrop_pos
      _ = (qs.take r ++ qs.drop r).prod := (List.prod_append).symm
      _ = qs.prod := by rw [hsp]
  have hdvd : mult * qs.prod ∣ D := mult_odd_prod_dvd hmult_dvd hmult_pow2
  exact (Nat.mul_le_mul_left mult (hmin.trans hprod_le)).trans (Nat.le_of_dvd hDpos hdvd)

set_option maxRecDepth 100000 in
private abbrev odd11_le40_complete :
    ∀ p : ℕ, p ≤ 40 → p.Prime → p ≠ 2 → p ∈ oddPrimes86.take 11 := by decide +kernel

set_option maxRecDepth 100000 in
private abbrev odd11_card : (oddPrimes86.take 11).toFinset.card = 11 := by decide +kernel

theorem mult_primorialOdd11_pow41_le {mult D : ℕ} (hDpos : 0 < D) (hmult_dvd : mult ∣ D)
    (hmult_pow2 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult)
    (hrcard : 11 ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card) :
    mult * primorialOdd 11 * 41 ^ (((Nat.primeFactors D).filter (· ≠ 2)).card - 11) ≤ D := by
  let S := (Nat.primeFactors D).filter (· ≠ 2)
  let qs := S.sort (· ≤ ·)
  have hqlen : qs.length = S.card := by simp [qs, S]
  have hqpw : qs.Pairwise (· < ·) :=
    pairwise_lt_of_le_nodup (Finset.pairwise_sort S (· ≤ ·)) (S.sort_nodup (· ≤ ·))
  have hqpr : ∀ x ∈ qs, x.Prime ∧ x ≠ 2 := by
    intro x hx
    have hxS := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)
    exact ⟨(Nat.mem_primeFactors.mp hxS.1).1, hxS.2⟩
  have htake_len : (qs.take 11).length = 11 := by
    dsimp only [S] at hqlen
    rw [List.length_take, hqlen]; omega
  have htake_pw : (qs.take 11).Pairwise (· < ·) := hqpw.sublist (List.take_sublist 11 qs)
  have htake_pr : ∀ x ∈ qs.take 11, x.Prime ∧ x ≠ 2 :=
    fun x hx => hqpr x (List.mem_of_mem_take hx)
  have htake_ge : ∀ a ∈ oddPrimes86.head?, ∀ x ∈ qs.take 11, a ≤ x := by
    intro a ha x hx
    simp only [oddPrimes86, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
    subst ha
    have hxpr := htake_pr x hx
    have := hxpr.1.two_le; omega
  have hmin : primorialOdd 11 ≤ (qs.take 11).prod := by
    unfold primorialOdd
    conv_lhs => rw [← htake_len]
    exact minTail_le_odd_prod oddPrimes86 oddPrimes86_pw
      (fun y hy => of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
      (fun p hp hpr ho _ _ _ => oddPrimes86_complete p hp hpr ho)
      (qs.take 11) htake_pw htake_pr htake_ge
  have hdrop_ge41 : ∀ x ∈ qs.drop 11, 41 ≤ x := by
    intro x hx
    by_contra! hlt41
    have hpw_app : (qs.take 11 ++ qs.drop 11).Pairwise (· < ·) := by
      rwa [List.take_append_drop]
    have hlt_x : ∀ y ∈ qs.take 11, y < x := fun y hy =>
      (List.pairwise_append.mp hpw_app).2.2 y hy x hx
    have hsub11 : (qs.take 11 ++ [x]).toFinset ⊆ (oddPrimes86.take 11).toFinset := by
      intro y hy
      rw [List.mem_toFinset] at hy ⊢
      rcases List.mem_append.mp hy with hyt | hyx
      · have hypr := htake_pr y hyt
        have hylt := hlt_x y hyt
        exact odd11_le40_complete y (by omega) hypr.1 hypr.2
      · simp only [List.mem_singleton] at hyx
        rw [hyx]
        have hxpr := hqpr x (List.mem_of_mem_drop hx)
        exact odd11_le40_complete x (by omega) hxpr.1 hxpr.2
    have hnd_app : (qs.take 11 ++ [x]).Nodup := by
      rw [List.nodup_append]
      refine ⟨(S.sort_nodup (· ≤ ·)).sublist (List.take_sublist 11 qs), List.nodup_singleton x, ?_⟩
      intro y hy z hz hEq
      simp only [List.mem_singleton] at hz
      rw [← hEq] at hz
      exact lt_irrefl _ (hz ▸ hlt_x y hy)
    have hcard_le := Finset.card_le_card hsub11
    rw [List.toFinset_card_of_nodup hnd_app, odd11_card] at hcard_le
    simp [htake_len] at hcard_le
  have hdrop_prod : 41 ^ (S.card - 11) ≤ (qs.drop 11).prod := by
    have hlen_drop : (qs.drop 11).length = S.card - 11 := by rw [List.length_drop, hqlen]
    rw [← hlen_drop]
    have haux : ∀ l : List ℕ, (∀ x ∈ l, 41 ≤ x) → 41 ^ l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons y ys ih =>
        intro hy
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (hy y (by simp)) (ih fun z hz => hy z (by simp [hz]))
    exact haux (qs.drop 11) hdrop_ge41
  have hq_prod : (qs.take 11).prod * (qs.drop 11).prod = qs.prod := by
    rw [← List.prod_append, List.take_append_drop]
  have hdvd : mult * qs.prod ∣ D := mult_odd_prod_dvd hmult_dvd hmult_pow2
  calc mult * primorialOdd 11 * 41 ^ (S.card - 11)
      ≤ mult * (qs.take 11).prod * (qs.drop 11).prod :=
        Nat.mul_le_mul (Nat.mul_le_mul_left mult hmin) hdrop_prod
    _ = mult * qs.prod := by rw [mul_assoc, hq_prod]
    _ ≤ D := Nat.le_of_dvd hDpos hdvd

set_option maxRecDepth 100000 in
private abbrev no_prime_450_456 : ∀ k : Fin 7, ¬ (450 + k.val).Prime := by decide +kernel

set_option maxRecDepth 16384 in
theorem window_false {mult r maxD D : ℕ} (hmult_pos : 0 < mult) (hmult_dvd : mult ∣ D)
    (hmult_pow2 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult)
    (hr : 2 ≤ r)
    (hrcard : ((Nat.primeFactors D).filter (· ≠ 2)).card = r)
    (hDlo : 1652555776 ≤ D) (hDhi : D ≤ maxD)
    (hp449 : mult * minTail oddPrimes86 (r - 2) * (449 * 457) > maxD)
    (hchk : runWindow mult r maxD = true)
    (hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 1652555776 →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (D : ℤ))) : False := by
  let S := (Nat.primeFactors D).filter (· ≠ 2)
  let qs := S.sort (· ≤ ·)
  have hqlen : qs.length = r := by simpa [qs, S] using hrcard
  have hqpw : qs.Pairwise (· < ·) :=
    pairwise_lt_of_le_nodup (Finset.pairwise_sort S (· ≤ ·)) (S.sort_nodup (· ≤ ·))
  have hqmem : ∀ x, x ∈ qs ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hqpr : ∀ x ∈ qs, x.Prime ∧ x ≠ 2 := by
    intro x hx
    have hxS := Finset.mem_filter.mp ((hqmem x).mp hx)
    exact ⟨(Nat.mem_primeFactors.mp hxS.1).1, hxS.2⟩
  have hq_nonempty : qs ≠ [] := by intro he; rw [he] at hqlen; simp at hqlen; omega
  let sub := qs.dropLast
  let p_last := qs.getLast hq_nonempty
  have hqeq : sub ++ [p_last] = qs := List.dropLast_append_getLast hq_nonempty
  have hsub_len : sub.length = r - 1 := by
    have := congrArg List.length hqeq
    simp [hqlen] at this
    omega
  have hprod_dvd : mult * qs.prod ∣ D := mult_odd_prod_dvd hmult_dvd hmult_pow2
  have hprod_sub_dvd : mult * sub.prod ∣ D := by
    obtain ⟨k, hk⟩ := hprod_dvd
    refine ⟨p_last * k, ?_⟩
    rw [hk, ← hqeq, List.prod_append, List.prod_singleton]
    ring
  obtain ⟨q, hDq⟩ := hprod_sub_dvd
  have hDpos : 0 < D := by omega
  have hp_last_dvd_q : p_last ∣ q := by
    obtain ⟨k, hk⟩ := hprod_dvd
    refine ⟨k, ?_⟩
    have h1 : (mult * sub.prod) * (p_last * k) = (mult * sub.prod) * q := by
      rw [← hDq, hk, ← hqeq, List.prod_append, List.prod_singleton]; ring
    have hms_pos : 0 < mult * sub.prod := by
      apply Nat.mul_pos hmult_pos
      apply List.prod_pos
      intro x hx
      exact (hqpr x (hqeq ▸ List.mem_append_left _ hx)).1.pos
    exact (Nat.mul_left_cancel hms_pos h1).symm
  have hq_pos : 0 < q := by
    by_contra! hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hDq
    omega
  have hpq : p_last ≤ q := Nat.le_of_dvd hq_pos hp_last_dvd_q
  have hsub_le449 : ∀ x ∈ sub, x ≤ 449 := by
    intro x hx
    by_contra! hgt449
    have hsub_ne : sub ≠ [] := by intro he; rw [he] at hx; simp at hx
    let pre := sub.dropLast
    let p_pen := sub.getLast hsub_ne
    have hsub_eq : pre ++ [p_pen] = sub := List.dropLast_append_getLast hsub_ne
    have hpre_len : pre.length = r - 2 := by
      have := congrArg List.length hsub_eq
      simp [hsub_len] at this
      omega
    have hsub_pw : sub.Pairwise (· < ·) := (List.pairwise_append.mp (hqeq ▸ hqpw)).1
    have hx_le_pen : x ≤ p_pen := by
      rw [← hsub_eq] at hx hsub_pw
      rcases List.mem_append.mp hx with hxp | hxl
      · exact Nat.le_of_lt ((List.pairwise_append.mp hsub_pw).2.2 x hxp p_pen (by simp))
      · simp only [List.mem_singleton] at hxl; omega
    have hpen_lt_last : p_pen < p_last := by
      have hpw' := List.pairwise_append.mp (hqeq ▸ hqpw)
      exact hpw'.2.2 p_pen (List.getLast_mem hsub_ne) p_last (by simp)
    have hlast_pr := hqpr p_last (hqeq ▸ List.mem_append_right _ (by simp))
    have hpen_ge : 449 ≤ p_pen := by omega
    have hlast_ge : 457 ≤ p_last := by
      by_contra! hlt457
      have h := no_prime_450_456 ⟨p_last - 450, by omega⟩
      have heq : 450 + (p_last - 450) = p_last := by omega
      rw [heq] at h
      exact h hlast_pr.1
    have hpre_prod : minTail oddPrimes86 (r - 2) ≤ pre.prod := by
      rw [← hpre_len]
      apply minTail_le_odd_prod oddPrimes86 oddPrimes86_pw
        (fun y hy => of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
        (fun p hp hpr ho _ _ _ => oddPrimes86_complete p hp hpr ho)
        pre
      · exact (List.pairwise_append.mp (hsub_eq ▸ hsub_pw)).1
      · intro y hy
        exact hqpr y (hqeq ▸ List.mem_append_left _ (hsub_eq ▸ List.mem_append_left _ hy))
      · intro a ha y hy
        simp only [oddPrimes86, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        have hypr := hqpr y (hqeq ▸ List.mem_append_left _ (hsub_eq ▸ List.mem_append_left _ hy))
        have := hypr.1.two_le; omega
    have hprod_ge : mult * minTail oddPrimes86 (r - 2) * (449 * 457) ≤ mult * qs.prod := by
      have hq_prod_eq : qs.prod = pre.prod * (p_pen * p_last) := by
        rw [← hqeq, ← hsub_eq, List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
        ring
      calc mult * minTail oddPrimes86 (r - 2) * (449 * 457)
          ≤ mult * pre.prod * (p_pen * p_last) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left mult hpre_prod) (Nat.mul_le_mul hpen_ge hlast_ge)
        _ = mult * qs.prod := by rw [hq_prod_eq]; ring
    have hle_D : mult * qs.prod ≤ D := Nat.le_of_dvd hDpos hprod_dvd
    omega
  have hsub_sublist : sub.Sublist oddPrimes86 := by
    apply sublist_of_sorted_subset oddPrimes86_pw (List.pairwise_append.mp (hqeq ▸ hqpw)).1
    intro x hx
    have hxpr := hqpr x (hqeq ▸ List.mem_append_left _ hx)
    exact oddPrimes86_complete x (hsub_le449 x hx) hxpr.1 hxpr.2
  have hge_all : ∀ a ∈ oddPrimes86.head?, ∀ x ∈ sub ++ [p_last], a ≤ x := by
    intro a ha x hx
    simp only [oddPrimes86, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
    subst ha
    have hxpr := hqpr x (hqeq ▸ hx)
    have := hxpr.1.two_le; omega
  have hlo3 : 3 ≤ p_last := by
    have hp := hqpr p_last (hqeq ▸ by simp)
    have := hp.1.two_le; omega
  have hDlo' : 1652555776 ≤ mult * sub.prod * q := by rw [← hDq]; exact hDlo
  have hDhi' : mult * sub.prod * q ≤ maxD := by rw [← hDq]; exact hDhi
  have hno' : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 1652555776 →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((mult * sub.prod * q : ℕ) : ℤ)) := by
    rw [← hDq]; exact hno
  exact checkDFS_sound maxD oddPrimes86 oddPrimes86_pw
    (fun y hy => of_decide_eq_true ((List.all_eq_true.mp oddPrimes86_le449) y hy))
    (fun p hp hpr ho _ _ _ => oddPrimes86_complete p hp hpr ho)
    (r - 1) mult 3 hmult_pos hchk sub p_last q hsub_sublist hsub_len (hqeq ▸ hqpw)
    (hqeq ▸ hqpr) hge_all hlo3 hpq hDlo' hDhi' hno'

set_option maxRecDepth 100000 in
theorem all_windows_false {D : ℕ} (hDlo : 1652555776 ≤ D) (hnot32 : ¬ 32 ∣ D)
    (hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 1652555776 →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (D : ℤ)))
    (hcase :
      (D % 2 = 1 ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 8 ∧ D ≤ 7500000000) ∨
      (D % 2 = 1 ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 9 ∧ D ≤ 34000000000) ∨
      (D % 2 = 1 ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 10 ∧ D ≤ 152000000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 7 ∧ D ≤ 7500000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 8 ∧ D ≤ 34000000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 9 ∧ D ≤ 152000000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 10 ∧ D ≤ 676000000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 6 ∧ D ≤ 7500000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 7 ∧ D ≤ 34000000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 8 ∧ D ≤ 152000000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 9 ∧ D ≤ 676000000000)) : False := by
  have hnd1 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ 1 := fun p hp _ hd => hp.ne_one (Nat.dvd_one.mp hd)
  have hnd4 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ 4 := by
    intro p hp ho hd
    have h2 : p ∣ 2 ^ 2 := by simpa using hd
    exact ho ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left hp.ne_one)
  rcases hcase with ⟨_, hr, hhi⟩ | ⟨_, hr, hhi⟩ | ⟨_, hr, hhi⟩ |
    ⟨h4, hr, hhi⟩ | ⟨h4, hr, hhi⟩ | ⟨h4, hr, hhi⟩ | ⟨h4, hr, hhi⟩ |
    ⟨h32, hr, hhi⟩ | ⟨h32, hr, hhi⟩ | ⟨h32, hr, hhi⟩ | ⟨h32, hr, hhi⟩
  · exact window_false (by decide) (one_dvd D) hnd1 (by decide) hr hDlo hhi (by decide) win_odd_8 hno
  · exact window_false (by decide) (one_dvd D) hnd1 (by decide) hr hDlo hhi (by decide) win_odd_9 hno
  · exact window_false (by decide) (one_dvd D) hnd1 (by decide) hr hDlo hhi (by decide) win_odd_10 hno
  · exact window_false (by decide) h4 hnd4 (by decide) hr hDlo hhi (by decide) win_4_7 hno
  · exact window_false (by decide) h4 hnd4 (by decide) hr hDlo hhi (by decide) win_4_8 hno
  · exact window_false (by decide) h4 hnd4 (by decide) hr hDlo hhi (by decide) win_4_9 hno
  · exact window_false (by decide) h4 hnd4 (by decide) hr hDlo hhi (by decide) win_4_10 hno
  · exact (hnot32 h32).elim
  · exact (hnot32 h32).elim
  · exact (hnot32 h32).elim
  · exact (hnot32 h32).elim

end A003171Sieve

namespace A003171Cutoff

private lemma log_4D_mul_sqrt_le {D0 D : ℕ} (hD0 : 3 ≤ D0) (hD : D0 ≤ D) :
    Real.sqrt (D0 : ℝ) * Real.log ((4 * D : ℕ) : ℝ) ≤
      Real.log ((4 * D0 : ℕ) : ℝ) * Real.sqrt (D : ℝ) := by
  have hD0R : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast (show 0 < D0 by omega)
  have hleR : (D0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hs0 : 0 < Real.sqrt (D0 : ℝ) := Real.sqrt_pos.mpr hD0R
  let u : ℝ := Real.sqrt ((D : ℝ) / (D0 : ℝ))
  have hu1 : 1 ≤ u := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div hD0R]
    exact hleR
  have hu0 : 0 < u := by linarith
  have hcastD : ((4 * D : ℕ) : ℝ) = ((4 * D0 : ℕ) : ℝ) * u ^ 2 := by
    dsimp [u]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  have hlogD : Real.log ((4 * D : ℕ) : ℝ) = Real.log ((4 * D0 : ℕ) : ℝ) + 2 * Real.log u := by
    rw [hcastD, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have hlog4D0_ge2 : (2 : ℝ) ≤ Real.log ((4 * D0 : ℕ) : ℝ) := by
    have h12 : (12 : ℝ) ≤ ((4 * D0 : ℕ) : ℝ) := by exact_mod_cast (show 12 ≤ 4 * D0 by omega)
    have he2 : Real.exp 2 ≤ 12 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h2]; nlinarith [Real.exp_pos 1]
    have hlog := Real.log_le_log (Real.exp_pos 2) (he2.trans h12)
    rwa [Real.log_exp] at hlog
  have hprod : Real.sqrt (D0 : ℝ) * u = Real.sqrt (D : ℝ) := by
    dsimp [u]
    rw [← Real.sqrt_mul hD0R.le, mul_div_cancel₀ _ hD0R.ne']
  have hmain : Real.log ((4 * D : ℕ) : ℝ) ≤ Real.log ((4 * D0 : ℕ) : ℝ) * u := by
    nlinarith
  calc Real.sqrt (D0 : ℝ) * Real.log ((4 * D : ℕ) : ℝ)
      ≤ Real.sqrt (D0 : ℝ) * (Real.log ((4 * D0 : ℕ) : ℝ) * u) :=
        mul_le_mul_of_nonneg_left hmain hs0.le
    _ = Real.log ((4 * D0 : ℕ) : ℝ) * (Real.sqrt (D0 : ℝ) * u) := by ring
    _ = Real.log ((4 * D0 : ℕ) : ℝ) * Real.sqrt (D : ℝ) := by rw [hprod]

private lemma exp_ge_poly4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private lemma log_le_of_exp_decomp {x : ℝ} (hx : 0 < x) (m : ℕ) (f : ℝ) (hf : 0 ≤ f)
    (hle : x ≤ (2.7182818283 : ℝ) ^ m * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24)) :
    Real.log x ≤ (m : ℝ) + f := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  have hem : (2.7182818283 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1 m
  have hef : 1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 ≤ Real.exp f := exp_ge_poly4 hf
  have hprod : x ≤ Real.exp ((m : ℝ) + f) := by
    rw [Real.exp_add]
    exact hle.trans (mul_le_mul hem hef (by positivity) (Real.exp_pos _).le)
  have hlog := Real.log_le_log hx hprod
  rwa [Real.log_exp] at hlog

private lemma bound_C_of_D0 {D D0 h : ℕ} {C : ℝ} (hC : 0 ≤ C) (hD0 : 3 ≤ D0) (hD : D0 ≤ D)
    (h1 : (h : ℝ) * C * Real.log ((4 * D0 : ℕ) : ℝ) ≤ Real.sqrt (D0 : ℝ)) :
    (h : ℝ) * C * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) := by
  have hmono := log_4D_mul_sqrt_le hD0 hD
  have hD0R : (0 : ℝ) < Real.sqrt (D0 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < D0 by omega))
  have hmul : Real.sqrt (D0 : ℝ) * ((h : ℝ) * C * Real.log ((4 * D : ℕ) : ℝ)) ≤
      Real.sqrt (D0 : ℝ) * Real.sqrt (D : ℝ) := by
    calc Real.sqrt (D0 : ℝ) * ((h : ℝ) * C * Real.log ((4 * D : ℕ) : ℝ))
        = (h : ℝ) * C * (Real.sqrt (D0 : ℝ) * Real.log ((4 * D : ℕ) : ℝ)) := by ring
      _ ≤ (h : ℝ) * C * (Real.log ((4 * D0 : ℕ) : ℝ) * Real.sqrt (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((h : ℝ) * C * Real.log ((4 * D0 : ℕ) : ℝ)) * Real.sqrt (D : ℝ) := by ring
      _ ≤ Real.sqrt (D0 : ℝ) * Real.sqrt (D : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  exact le_of_mul_le_mul_left hmul hD0R

private lemma bound_C28_of_D0 {D D0 h : ℕ} (hD0 : 3 ≤ D0) (hD : D0 ≤ D)
    (hmax : ℕ) (hh : h ≤ hmax) (s0 : ℕ) (hs0 : s0 ^ 2 ≤ D0)
    (m : ℕ) (f : ℝ) (hf : 0 ≤ f)
    (hexp : ((4 * D0 : ℕ) : ℝ) ≤ (2.7182818283 : ℝ) ^ m * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24))
    (hineq : (hmax : ℝ) * 28 * ((m : ℝ) + f) ≤ (s0 : ℝ)) :
    (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) := by
  have hlog0 : Real.log ((4 * D0 : ℕ) : ℝ) ≤ (m : ℝ) + f :=
    log_le_of_exp_decomp (by exact_mod_cast (show 0 < 4 * D0 by omega)) m f hf hexp
  have hsqrt0 : (s0 : ℝ) ≤ Real.sqrt (D0 : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hs0)
  have hlog0_nn : 0 ≤ Real.log ((4 * D0 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * D0 by omega))
  have hhR : (h : ℝ) ≤ (hmax : ℝ) := by exact_mod_cast hh
  have h1 : (h : ℝ) * 28 * Real.log ((4 * D0 : ℕ) : ℝ) ≤ Real.sqrt (D0 : ℝ) := by
    have hm_nn : 0 ≤ (m : ℝ) + f := by positivity
    have ha : (h : ℝ) * 28 * Real.log ((4 * D0 : ℕ) : ℝ) ≤ (hmax : ℝ) * 28 * ((m : ℝ) + f) := by
      nlinarith
    linarith
  exact bound_C_of_D0 (by norm_num) hD0 hD h1

private lemma nat_linear_le_pow3 (k : ℕ) (hk : 1 ≤ k) :
    32768 * (35 + 4 * k) ≤ 1926231 * 3 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ m =>
      have ih' := ih (by omega)
      have hpow : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [pow_succ']
      omega

private lemma bound_C32_large_r {D mult r h : ℕ} (hmult_pos : 0 < mult) (hmult_le : mult ≤ 32)
    (hr12 : 12 ≤ r)
    (hD_ge : mult * 3710368266255 * 41 ^ (r - 11) ≤ D)
    (hh : (h : ℝ) ≤ ((2 ^ (10 + (r - 11)) : ℕ) : ℝ) * Real.sqrt (mult : ℝ)) :
    (h : ℝ) * 32 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) := by
  let k := r - 11
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  let D0 := mult * 3710368266255 * 41 ^ k
  have hD0_ge3 : 3 ≤ D0 := by
    have h1 : 1 ≤ 41 ^ k := Nat.one_le_pow k 41 (by decide)
    dsimp [D0]
    nlinarith
  have hlog_base : Real.log ((4 * mult * 3710368266255 : ℕ) : ℝ) ≤ 35 := by
    have hle : ((4 * mult * 3710368266255 : ℕ) : ℝ) ≤ (2.7182818283 : ℝ) ^ (35 : ℕ) * (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6 + 0 ^ 4 / 24) := by
      have hm : ((4 * mult * 3710368266255 : ℕ) : ℝ) ≤ ((4 * 32 * 3710368266255 : ℕ) : ℝ) := by
        exact_mod_cast (show 4 * mult * 3710368266255 ≤ 4 * 32 * 3710368266255 by omega)
      have hnum : ((4 * 32 * 3710368266255 : ℕ) : ℝ) ≤ (2.7182818283 : ℝ) ^ (35 : ℕ) * (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6 + 0 ^ 4 / 24) := by
        norm_num
      exact hm.trans hnum
    have h := log_le_of_exp_decomp (by exact_mod_cast (show 0 < 4 * mult * 3710368266255 by omega)) 35 0 (le_refl 0) hle
    simpa using h
  have hlog41 : Real.log (41 : ℝ) ≤ 4 := by
    have hle : (41 : ℝ) ≤ (2.7182818283 : ℝ) ^ (4 : ℕ) * (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6 + 0 ^ 4 / 24) := by
      norm_num
    have h := log_le_of_exp_decomp (by norm_num) 4 0 (le_refl 0) hle
    simpa using h
  have hlogD0 : Real.log ((4 * D0 : ℕ) : ℝ) ≤ 35 + 4 * (k : ℝ) := by
    have hcast : ((4 * D0 : ℕ) : ℝ) = ((4 * mult * 3710368266255 : ℕ) : ℝ) * (41 : ℝ) ^ k := by
      dsimp [D0]; push_cast; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    nlinarith
  have hsqrtD0 : Real.sqrt (mult : ℝ) * (1926231 : ℝ) * (6 : ℝ) ^ k ≤ Real.sqrt (D0 : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hcast : ((D0 : ℕ) : ℝ) = (mult : ℝ) * (3710368266255 : ℝ) * (41 : ℝ) ^ k := by
      dsimp [D0]; push_cast; ring
    rw [hcast, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg mult)]
    have h1 : (1926231 : ℝ) ^ 2 ≤ 3710368266255 := by norm_num
    have h2 : ((6 : ℝ) ^ k) ^ 2 ≤ (41 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hm_nn : (0 : ℝ) ≤ (mult : ℝ) := Nat.cast_nonneg mult
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hm_nn) h2 (by positivity) (by positivity)
  have hnatR : (32768 : ℝ) * (35 + 4 * (k : ℝ)) ≤ 1926231 * (3 : ℝ) ^ k := by
    exact_mod_cast nat_linear_le_pow3 k hk1
  have h1 : (h : ℝ) * 32 * Real.log ((4 * D0 : ℕ) : ℝ) ≤ Real.sqrt (D0 : ℝ) := by
    have hlogD0_nn : 0 ≤ Real.log ((4 * D0 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * D0 by omega))
    have hpow2 : ((2 ^ (10 + k) : ℕ) : ℝ) * 32 = 32768 * (2 : ℝ) ^ k := by
      push_cast; rw [pow_add]; ring
    have hstep1 : (h : ℝ) * 32 * Real.log ((4 * D0 : ℕ) : ℝ) ≤
        (((2 ^ (10 + k) : ℕ) : ℝ) * Real.sqrt (mult : ℝ)) * 32 * (35 + 4 * (k : ℝ)) := by
      have ha : (h : ℝ) * 32 ≤ ((2 ^ (10 + k) : ℕ) : ℝ) * Real.sqrt (mult : ℝ) * 32 := by nlinarith
      exact mul_le_mul ha hlogD0 hlogD0_nn (by positivity)
    have hstep2 : (((2 ^ (10 + k) : ℕ) : ℝ) * Real.sqrt (mult : ℝ)) * 32 * (35 + 4 * (k : ℝ)) =
        Real.sqrt (mult : ℝ) * (2 : ℝ) ^ k * (32768 * (35 + 4 * (k : ℝ))) := by
      rw [show (((2 ^ (10 + k) : ℕ) : ℝ) * Real.sqrt (mult : ℝ)) * 32 =
        Real.sqrt (mult : ℝ) * (((2 ^ (10 + k) : ℕ) : ℝ) * 32) by ring, hpow2]
      ring
    have hstep3 : Real.sqrt (mult : ℝ) * (2 : ℝ) ^ k * (32768 * (35 + 4 * (k : ℝ))) ≤
        Real.sqrt (mult : ℝ) * (1926231 : ℝ) * (6 : ℝ) ^ k := by
      have h6 : (2 : ℝ) ^ k * (3 : ℝ) ^ k = (6 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      calc Real.sqrt (mult : ℝ) * (2 : ℝ) ^ k * (32768 * (35 + 4 * (k : ℝ)))
          ≤ Real.sqrt (mult : ℝ) * (2 : ℝ) ^ k * (1926231 * (3 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hnatR (by positivity)
        _ = Real.sqrt (mult : ℝ) * 1926231 * ((2 : ℝ) ^ k * (3 : ℝ) ^ k) := by ring
        _ = Real.sqrt (mult : ℝ) * 1926231 * (6 : ℝ) ^ k := by rw [h6]
    exact hstep1.trans (hstep2.le.trans (hstep3.trans hsqrtD0))
  exact bound_C_of_D0 (by norm_num) hD0_ge3 hD_ge h1

theorem analytic_bound_of_outside_windows {D : ℕ}
    (hD : 1652555776 ≤ D)
    (h03 : D % 4 = 0 ∨ D % 4 = 3)
    (hprim10 : ∀ mult : ℕ, mult ∣ D → (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult) →
      10 ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card → mult * 100280245065 ≤ D)
    (hprim11 : ∀ mult : ℕ, mult ∣ D → (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult) →
      11 ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card →
      mult * 3710368266255 * 41 ^ (((Nat.primeFactors D).filter (· ≠ 2)).card - 11) ≤ D)
    (hout : ¬ (
      (D % 2 = 1 ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 8 ∧ D ≤ 7500000000) ∨
      (D % 2 = 1 ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 9 ∧ D ≤ 34000000000) ∨
      (D % 2 = 1 ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 10 ∧ D ≤ 152000000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 7 ∧ D ≤ 7500000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 8 ∧ D ≤ 34000000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 9 ∧ D ≤ 152000000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 10 ∧ D ≤ 676000000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 6 ∧ D ≤ 7500000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 7 ∧ D ≤ 34000000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 8 ∧ D ≤ 152000000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 9 ∧ D ≤ 676000000000))) :
    let r : ℕ := ((Nat.primeFactors D).filter (· ≠ 2)).card
    let h : ℕ := if 32 ∣ D then 2 ^ (r + 1) else if 4 ∣ D then 2 ^ r else 2 ^ (r - 1)
    (r ≤ 11 ∧ (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ)) ∨
    (h : ℝ) * 32 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) := by
  intro r h
  have hnd1 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ 1 := fun p hp _ hd => hp.ne_one (Nat.dvd_one.mp hd)
  have hnd4 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ 4 := by
    intro p hp ho hd
    have h2 : p ∣ 2 ^ 2 := by simpa using hd
    exact ho ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left hp.ne_one)
  have hnd32 : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ 32 := by
    intro p hp ho hd
    have h2 : p ∣ 2 ^ 5 := by simpa using hd
    exact ho ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left hp.ne_one)
  by_cases hr12 : 12 ≤ r
  · right
    by_cases h32 : 32 ∣ D
    · have hh_eq : h = 2 ^ (r + 1) := by dsimp [h]; rw [if_pos h32]
      have hge := hprim11 32 h32 hnd32 (by omega)
      apply bound_C32_large_r (mult := 32) (r := r) (by decide) (by decide) hr12 hge
      rw [hh_eq]
      have h4le : (4 : ℝ) ≤ Real.sqrt 32 := Real.le_sqrt_of_sq_le (by norm_num)
      have hexp : r + 1 = (10 + (r - 11)) + 2 := by omega
      conv_lhs => rw [hexp, pow_add]
      push_cast
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (10 + (r - 11))]
    · by_cases h4 : 4 ∣ D
      · have hh_eq : h = 2 ^ r := by dsimp [h]; rw [if_neg h32, if_pos h4]
        have hge := hprim11 4 h4 hnd4 (by omega)
        apply bound_C32_large_r (mult := 4) (r := r) (by decide) (by decide) hr12 hge
        rw [hh_eq]
        have h2eq : (2 : ℝ) = Real.sqrt 4 := by norm_num
        have hexp : r = (10 + (r - 11)) + 1 := by omega
        conv_lhs => rw [hexp, pow_add]
        push_cast
        rw [← h2eq]
      · have hh_eq : h = 2 ^ (r - 1) := by dsimp [h]; rw [if_neg h32, if_neg h4]
        have hge := hprim11 1 (one_dvd D) hnd1 (by omega)
        apply bound_C32_large_r (mult := 1) (r := r) (by decide) (by decide) hr12 hge
        rw [hh_eq]
        conv_lhs => rw [show r - 1 = 10 + (r - 11) by omega]
        simp
  · left
    have hr11 : r ≤ 11 := by omega
    refine ⟨hr11, ?_⟩
    -- 6 clean threshold helpers for h <= 64, 128, 256, 512, 1024, 2048:
    have h64 : h ≤ 64 → 1652555776 ≤ D → (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) :=
      fun hh hD' => bound_C28_of_D0 (by decide) hD' 64 hh 40651 (by decide) 22 (68 / 100) (by norm_num) (by norm_num) (by norm_num)
    have h128 : h ≤ 128 → 7500000000 ≤ D → (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) :=
      fun hh hD' => bound_C28_of_D0 (by decide) hD' 128 hh 86602 (by decide) 24 (16 / 100) (by norm_num) (by norm_num) (by norm_num)
    have h256 : h ≤ 256 → 34000000000 ≤ D → (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) :=
      fun hh hD' => bound_C28_of_D0 (by decide) hD' 256 hh 184390 (by decide) 25 (72 / 100) (by norm_num) (by norm_num) (by norm_num)
    have h512 : h ≤ 512 → 152000000000 ≤ D → (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) :=
      fun hh hD' => bound_C28_of_D0 (by decide) hD' 512 hh 389871 (by decide) 27 (19 / 100) (by norm_num) (by norm_num) (by norm_num)
    have h1024 : h ≤ 1024 → 676000000000 ≤ D → (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) :=
      fun hh hD' => bound_C28_of_D0 (by decide) hD' 1024 hh 822192 (by decide) 28 (67 / 100) (by norm_num) (by norm_num) (by norm_num)
    have h2048 : h ≤ 2048 → 3208967842080 ≤ D → (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) :=
      fun hh hD' => bound_C28_of_D0 (by decide) hD' 2048 hh 1791359 (by decide) 31 (23 / 100) (by norm_num) (by norm_num) (by norm_num)
    have h4096 : h ≤ 4096 → 118731784520160 ≤ D → (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) :=
      fun hh hD' => bound_C28_of_D0 (by decide) hD' 4096 hh 10896411 (by decide) 34 (0 / 100) (by norm_num) (by norm_num) (by norm_num)
    by_cases h32 : 32 ∣ D
    · have hh_eq : h = 2 ^ (r + 1) := by dsimp [h]; rw [if_pos h32]
      by_cases hr5 : r ≤ 5
      · exact h64 (by rw [hh_eq]; exact (Nat.pow_le_pow_right (show 0 < 2 by decide) (show r + 1 ≤ 6 by omega)).trans (by decide)) hD
      by_cases hr6 : r = 6
      · have hgt : 7500000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h32, hr6, hle⟩))))))))
        exact h128 (by rw [hh_eq, hr6]; decide) (by omega)
      by_cases hr7 : r = 7
      · have hgt : 34000000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h32, hr7, hle⟩)))))))))
        exact h256 (by rw [hh_eq, hr7]; decide) (by omega)
      by_cases hr8 : r = 8
      · have hgt : 152000000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h32, hr8, hle⟩))))))))))
        exact h512 (by rw [hh_eq, hr8]; decide) (by omega)
      by_cases hr9 : r = 9
      · have hgt : 676000000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h32, hr9, hle⟩))))))))))
        exact h1024 (by rw [hh_eq, hr9]; decide) (by omega)
      by_cases hr10 : r = 10
      · have hge := hprim10 32 h32 hnd32 (by omega)
        exact h2048 (by rw [hh_eq, hr10]; decide) hge
      · have hr11eq : r = 11 := by omega
        have hge := hprim11 32 h32 hnd32 (by omega)
        change 32 * 3710368266255 * 41 ^ (r - 11) ≤ D at hge
        rw [hr11eq, Nat.sub_self, pow_zero, mul_one] at hge
        exact h4096 (by rw [hh_eq, hr11eq]; decide) hge
    · by_cases h4 : 4 ∣ D
      · have hh_eq : h = 2 ^ r := by dsimp [h]; rw [if_neg h32, if_pos h4]
        by_cases hr6 : r ≤ 6
        · exact h64 (by rw [hh_eq]; exact (Nat.pow_le_pow_right (show 0 < 2 by decide) hr6).trans (by decide)) hD
        by_cases hr7 : r = 7
        · have hgt : 7500000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hr7, hle⟩))))
          exact h128 (by rw [hh_eq, hr7]; decide) (by omega)
        by_cases hr8 : r = 8
        · have hgt : 34000000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hr8, hle⟩)))))
          exact h256 (by rw [hh_eq, hr8]; decide) (by omega)
        by_cases hr9 : r = 9
        · have hgt : 152000000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hr9, hle⟩))))))
          exact h512 (by rw [hh_eq, hr9]; decide) (by omega)
        by_cases hr10 : r = 10
        · have hgt : 676000000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hr10, hle⟩)))))))
          exact h1024 (by rw [hh_eq, hr10]; decide) (by omega)
        · have hr11eq : r = 11 := by omega
          have hge := hprim11 4 h4 hnd4 (by omega)
          change 4 * 3710368266255 * 41 ^ (r - 11) ≤ D at hge
          rw [hr11eq, Nat.sub_self, pow_zero, mul_one] at hge
          exact h2048 (by rw [hh_eq, hr11eq]; decide) (by omega)
      · have hodd : D % 2 = 1 := by
          rcases h03 with h0 | h3
          · exfalso; exact h4 (Nat.dvd_of_mod_eq_zero h0)
          · omega
        have hh_eq : h = 2 ^ (r - 1) := by dsimp [h]; rw [if_neg h32, if_neg h4]
        by_cases hr7 : r ≤ 7
        · exact h64 (by rw [hh_eq]; exact (Nat.pow_le_pow_right (show 0 < 2 by decide) (show r - 1 ≤ 6 by omega)).trans (by decide)) hD
        by_cases hr8 : r = 8
        · have hgt : 7500000000 < D := by by_contra! hle; exact hout (Or.inl ⟨hodd, hr8, hle⟩)
          exact h128 (by rw [hh_eq, hr8]; decide) (by omega)
        by_cases hr9 : r = 9
        · have hgt : 34000000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inl ⟨hodd, hr9, hle⟩))
          exact h256 (by rw [hh_eq, hr9]; decide) (by omega)
        by_cases hr10 : r = 10
        · have hgt : 152000000000 < D := by by_contra! hle; exact hout (Or.inr (Or.inr (Or.inl ⟨hodd, hr10, hle⟩)))
          exact h512 (by rw [hh_eq, hr10]; decide) (by omega)
        · have hr11eq : r = 11 := by omega
          have hge := hprim11 1 (one_dvd D) hnd1 (by omega)
          change 1 * 3710368266255 * 41 ^ (r - 11) ≤ D at hge
          rw [hr11eq, Nat.sub_self, pow_zero, mul_one] at hge
          exact h1024 (by rw [hh_eq, hr11eq]; decide) (by omega)

end A003171Cutoff

private theorem order_bound_no32 :
    ∀ D : ℕ, ¬ 32 ∣ D → A309129Order.hasOneClassPerGenus D → D ≤ 7392 := by
  intro D hnot32 hD
  by_contra! hgt
  have h03 : D % 4 = 0 ∨ D % 4 = 3 := hD.2.1
  have hno : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < D →
      ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (D : ℤ)) := by
    intro p hp ho h4 hs
    have hle := OneClassTheory.no_small_split hD hp ho hs
    omega
  by_cases hlow : D < 1652555776
  · exact A003171Sieve.low_range_false hgt hlow h03 hno
  · have hDlo : 1652555776 ≤ D := by omega
    have hno165 : ∀ p : ℕ, p.Prime → p ≠ 2 → 4 * p ^ 2 < 1652555776 →
        ¬ (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (D : ℤ)) :=
      fun p hp ho h4 => hno p hp ho (by omega)
    have hout : ¬ (
      (D % 2 = 1 ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 8 ∧ D ≤ 7500000000) ∨
      (D % 2 = 1 ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 9 ∧ D ≤ 34000000000) ∨
      (D % 2 = 1 ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 10 ∧ D ≤ 152000000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 7 ∧ D ≤ 7500000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 8 ∧ D ≤ 34000000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 9 ∧ D ≤ 152000000000) ∨
      (4 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 10 ∧ D ≤ 676000000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 6 ∧ D ≤ 7500000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 7 ∧ D ≤ 34000000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 8 ∧ D ≤ 152000000000) ∨
      (32 ∣ D ∧ ((Nat.primeFactors D).filter (· ≠ 2)).card = 9 ∧ D ≤ 676000000000)) :=
      fun hcase => A003171Sieve.all_windows_false hDlo hnot32 hno165 hcase
    have hprim10 : ∀ mult : ℕ, mult ∣ D → (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult) →
        10 ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card → mult * 100280245065 ≤ D := by
      intro mult hmd hmp hr10
      have h := A003171Sieve.mult_primorialOdd_le (by omega) hmd hmp hr10
      have heq : A003171Sieve.primorialOdd 10 = 100280245065 := by decide
      rwa [heq] at h
    have hprim11 : ∀ mult : ℕ, mult ∣ D → (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ mult) →
        11 ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card →
        mult * 3710368266255 * 41 ^ (((Nat.primeFactors D).filter (· ≠ 2)).card - 11) ≤ D := by
      intro mult hmd hmp hr11
      have h := A003171Sieve.mult_primorialOdd11_pow41_le (by omega) hmd hmp hr11
      have hle : 3710368266255 ≤ A003171Sieve.primorialOdd 11 := by decide
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left mult hle)).trans h
    have hbound := A003171Cutoff.analytic_bound_of_outside_windows hDlo h03 hprim10 hprim11 hout
    let r : ℕ := ((Nat.primeFactors D).filter (· ≠ 2)).card
    let h : ℕ := if 32 ∣ D then 2 ^ (r + 1) else if 4 ∣ D then 2 ^ r else 2 ^ (r - 1)
    have hh_pos : 0 < h := by
      dsimp [h]; split_ifs <;> positivity
    have hcard_eq : (D.primeFactors.erase 2).card = r := by
      dsimp [r]
      congr 1
      ext p
      simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    have hh_cast : ((if 32 ∣ D then (2 : ℝ) else if 4 ∣ D then 1 else 1 / 2) *
        2 ^ (D.primeFactors.erase 2).card) = (h : ℝ) := by
      rw [hcard_eq]
      dsimp [h]
      rw [if_neg hnot32, if_neg hnot32]
      by_cases h4 : 4 ∣ D
      · rw [if_pos h4, if_pos h4]; push_cast; ring
      · rw [if_neg h4, if_neg h4]
        have hr_pos : 1 ≤ r := by
          have hodd : D % 2 = 1 := by
            rcases h03 with h0 | h3
            · exfalso; exact h4 (Nat.dvd_of_mod_eq_zero h0)
            · omega
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
          have hp2 : p ≠ 2 := by
            intro hp_eq
            subst hp_eq
            have := Nat.dvd_iff_mod_eq_zero.mp hpd
            omega
          have hmem : p ∈ (Nat.primeFactors D).filter (· ≠ 2) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, hp2⟩
          exact Finset.card_pos.mpr ⟨p, hmem⟩
        have hr_eq : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        rw [hr_eq]; push_cast; ring
    have hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 4 ≤ (X : ℝ) → ∀ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
          ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
        (P.card : ℝ) ≤ Real.pi * (h : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) := by
      intro X hX P hP
      have hXpos : 0 < X := by
        have hs : (0 : ℝ) < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < D by omega))
        have hXR : (0 : ℝ) < (X : ℝ) := by linarith
        exact_mod_cast hXR
      have hc := OneClassTheory.count_split hgt hXpos hD P hP
      rw [hh_cast] at hc
      linarith [show (Real.pi * (h : ℝ) / Real.sqrt (D : ℝ)) * (X : ℝ) =
        Real.pi * (h : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) by ring]
    exact A003171DetBridge.contra_large_3171 hDlo hh_pos hno hcard hbound

theorem OMA.solution : OMA.R_oeis_a309129_R3_H2_R1.H1 := by
  intro m hm hsq h8 ht
  have hnot4 : ¬ 4 ∣ m := fun h => Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two h
  have hnot32m : ¬ 32 ∣ m := fun h => hnot4 (dvd_trans (by decide : 4 ∣ 32) h)
  have hnot32_4m : ¬ 32 ∣ 4 * m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact hnot4 ⟨2 * k, by omega⟩
  have hm4 : m % 4 ≠ 0 := fun h => hnot4 (Nat.dvd_of_mod_eq_zero h)
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · have hle := order_bound_no32 (4 * m) hnot32_4m
      (A309129Not7.mod4_12_one_class (by omega) hsq (Or.inl h1) ht)
    omega
  · have hle := order_bound_no32 (4 * m) hnot32_4m
      (A309129Not7.mod4_12_one_class (by omega) hsq (Or.inr h2) ht)
    omega
  · have hle := order_bound_no32 m hnot32m
      (A309129Not7.mod8_3_one_class (by omega) hsq h3 ht)
    omega
