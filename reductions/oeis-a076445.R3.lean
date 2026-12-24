import OMAStatements.S_oeis_a076445

/-!
Three consecutive powerful numbers. Builds on @nixhound's R2.
The lemmas square_cube_form, powerful_product and kernel_residue below
are reproduced from that reduction (Apache-2.0).

The square-middle test in R2 includes a=0, b=7, t=1.
Here we keep the genuine 4-divisibility of the middle term. In the
square case we descend to a smaller triple unless the root itself
is not powerful. Both new hypotheses are necessary, by coprimality
of the two odd neighbors, and jointly sufficient.
-/

namespace OMA.R_oeis_a076445_R3
open OMA.S_oeis_a076445

def H1 : Prop := ∀ t : ℕ, 2 ≤ t → 2 ∣ t → ¬ Powerful t →
    Powerful (t-1) → Powerful (t+1) → ¬ Powerful (t^2+1)

def H2 : Prop := ∀ a b t d : ℕ, 0 < a → 0 < t →
    Squarefree b → b%8=7 → Squarefree d → 1 < d →
    4 ∣ t^2*d^3 → (t^2*d^3)^2 ≠ a^2*b^3+1

theorem zero_obstruction :
    ¬ (∀ a b t : ℕ, Squarefree b → b%8=7 → t^4 ≠ a^2*b^3+1) := by
  intro h
  exact h 0 7 1 ((by norm_num : Nat.Prime 7).squarefree) (by decide) (by decide)

lemma square_cube_form {m : ℕ} (hm : Powerful m) :
    ∃ a b : ℕ, Squarefree b ∧ m = a ^ 2 * b ^ 3 := by
  obtain ⟨b, s, hb, hs, he, hf⟩ := Nat.sq_mul_squarefree_of_pos hm.1
  have div : b ∣ s := by
    rw [← Nat.prod_primeFactors_of_squarefree hf, Nat.prod_primeFactors_dvd_iff hs.ne']
    intro p hp
    obtain ⟨prime, pb, _⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨prime, ?_, hs.ne'⟩
    by_contra pn
    have cp := ((prime.coprime_iff_not_dvd.mpr pn).pow_left 2).pow_right 2
    have pm : p ∣ m := he ▸ dvd_mul_of_dvd_right pb _
    have ps := hm.2 p prime pm
    rw [← he] at ps
    exact (Nat.squarefree_iff_prime_squarefree.mp hf p prime)
      (by simpa [pow_two] using cp.dvd_of_dvd_mul_left ps)
  obtain ⟨a, ha⟩ := div
  exact ⟨a, b, hf, by rw [← he, ha]; ring⟩

lemma powerful_product {u v : ℕ} (hu : Powerful u) (hv : Powerful v) :
    Powerful (u*v) := by
  refine ⟨Nat.mul_pos hu.1 hv.1, ?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (hu.2 p hp h) v
  · exact dvd_mul_of_dvd_right (hv.2 p hp h) u

lemma kernel_residue {a b x : ℕ} (hx : 4 ∣ x)
    (he : x ^ 2 = a ^ 2 * b ^ 3 + 1) : b % 8 = 7 := by
  obtain ⟨k, rfl⟩ := hx
  have h := congrArg (fun z : ℕ => z % 8) he
  have hl : (4*k)^2 % 8 = 0 := by
    rw [show (4*k)^2 = 8*(2*k^2) by ring]
    simp
  change (4*k)^2 % 8 = (a^2*b^3+1)%8 at h
  rw [hl, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod b] at h
  have ha := Nat.mod_lt a (by decide : 0 < 8)
  have hb := Nat.mod_lt b (by decide : 0 < 8)
  interval_cases (a % 8) <;> interval_cases (b % 8) <;> norm_num at *


lemma power {a k : ℕ} (ha : 0 < a) (hk : 2 ≤ k) : Powerful (a^k) := by
  refine ⟨pow_pos ha _, fun p hp h => ?_⟩
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow _ hk)

lemma extract {a b : ℕ} (hc : a.Coprime b) (h : Powerful (a*b)) : Powerful a := by
  refine ⟨Nat.pos_of_mul_pos_right h.1, fun p hp hd => ?_⟩
  have hv := h.2 p hp (dvd_mul_of_dvd_left hd b)
  exact ((hc.of_dvd_left hd).pow_left 2).dvd_of_dvd_mul_right hv

lemma odd_neighbors {x : ℕ} (hl : 2 ≤ x) (he : 2 ∣ x) : (x-1).Coprime (x+1) := by
  let a := (x-1).gcd (x+1)
  have h : a ∣ x-1 := Nat.gcd_dvd_left _ _
  have g : a ∣ x+1 := Nat.gcd_dvd_right _ _
  have sub : a ∣ 2 := by
    have hh := Nat.dvd_sub g h
    rwa [show x+1-(x-1)=2 by omega] at hh
  have le := Nat.le_of_dvd (by decide : 0<2) sub
  have pos : 0<a := Nat.gcd_pos_of_pos_right _ (by omega)
  change a=1
  by_contra! ne
  have : a=2 := by omega
  rw [this] at h
  omega

lemma identity {x : ℕ} (hl : 2 ≤ x) : (x-1)*(x+1)+1=x^2 := by
  have h : x-1+1=x := by omega
  nlinarith

lemma split_pair {x : ℕ} (hl : 2 ≤ x) (he : 2 ∣ x)
    (h : Powerful ((x-1)*(x+1))) : Powerful (x-1) ∧ Powerful (x+1) := by
  have hc := odd_neighbors hl he
  exact ⟨extract hc h,extract hc.symm (by rwa [Nat.mul_comm])⟩

lemma excluded (sol : type_of% @OMA.S_oeis_a076445.main) {x : ℕ} (hl : 2 ≤ x)
    (hm : Powerful (x-1)) (hc : Powerful x) (hp : Powerful (x+1)) : False := by
  exact sol ⟨x-1,hm,by rwa [show x-1+1=x by omega],by rwa [show x-1+2=x+1 by omega]⟩

theorem necessary (sol : type_of% @OMA.S_oeis_a076445.main) : H1 ∧ H2 := by
  constructor
  · intro t hl _ _ l r z
    have eq := identity hl
    have gt : 2 ≤ t^2 := by nlinarith
    have po : Powerful (t^2-1) := by
      rw [show t^2-1=(t-1)*(t+1) by omega]
      exact powerful_product l r
    exact excluded sol gt po (power (by omega) (by decide)) z
  · intro a b t d ha ht hb _ _ hd four eq
    let x := t^2*d^3
    have hx : Powerful x := powerful_product (power ht (by decide)) (power (by omega) (by decide))
    change 4 ∣ x at four
    have gt : 2 ≤ x := by have := hx.1; omega
    have E := identity gt
    change x^2=a^2*b^3+1 at eq
    have po : Powerful ((x-1)*(x+1)) := by
      rw [show (x-1)*(x+1)=a^2*b^3 by omega]
      exact powerful_product (power ha (by decide)) (power (Nat.pos_of_ne_zero hb.ne_zero) (by decide))
    obtain ⟨l,r⟩ := split_pair gt (by omega) po
    exact excluded sol gt l hx r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076445.main := by
  intro h1 h2
  have all (n : ℕ) : Powerful n → Powerful (n+1) → Powerful (n+2) → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hm hp
      have four : 4 ∣ n+1 := by
        by_cases h : 2 ∣ n+1
        · exact hm.2 2 Nat.prime_two h
        · have h0 := hn.2 2 Nat.prime_two (by omega)
          have h2' := hp.2 2 Nat.prime_two (by omega)
          norm_num at h0 h2'
          omega
      obtain ⟨t,d,hd,ht⟩ := square_cube_form hm
      have pos : 0 < t := by
        by_contra! hx
        simp [show t=0 by omega] at ht
      by_cases sq : d=1
      · simp [sq] at ht
        have gt : 2 ≤ t := by
          by_contra! hx
          rw [show t=1 by omega] at ht
          omega
        have hev : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow
          (show 2 ∣ t^2 by rw [← ht];omega)
        have eq := identity gt
        obtain ⟨l,r⟩ := split_pair gt hev (show Powerful ((t-1)*(t+1)) by
          rwa [show (t-1)*(t+1)=n by omega])
        have nop : ¬Powerful t := by
          intro h
          have tt : t < t^2 := by nlinarith
          exact ih (t-1) (by omega) l (by rwa [show t-1+1=t by omega])
            (by rwa [show t-1+2=t+1 by omega])
        exact h1 t gt hev nop l r (by rwa [← ht])
      obtain ⟨a,b,hb,he⟩ := square_cube_form (powerful_product hn hp)
      have ha : 0<a := by
        have h := (powerful_product hn hp).1
        rw [he] at h
        by_contra! hx
        simp [show a=0 by omega] at h
      have pell : (n+1)^2=a^2*b^3+1 := by nlinarith only [he]
      have res := kernel_residue four pell
      rw [ht] at four pell
      exact h2 a b t d ha pos hb res hd (by have := hd.ne_zero;omega) four pell
  rintro ⟨n,l,m,r⟩
  exact all n l m r

end OMA.R_oeis_a076445_R3
