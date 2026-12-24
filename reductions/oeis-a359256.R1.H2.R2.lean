import OMAReductions.R_oeis_a359256_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a359256.R1.H2

/-!
A bound on the number of intervals of missing multiples, together with a
square-root spacing estimate, implies surjectivity.
The argument up to cover_iff follows the reduction in PR #193073.
-/

-- Credit: @Deldor14
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/277a11d27f27c44fb0971174970eb9aba4aec562/reductions/oeis-a359256.R1.H2.R1.lean
namespace OMA.R_oeis_a359256_R1_H2_R2
open OMA.S_oeis_a359256
open OMA.R_oeis_a359256_R1 (length_terms terms_succ a_eq mem_terms a_add_three a_one)

private theorem from_mem {k v : ℕ} (h : v ∈ terms k) : (∃ n : ℕ, 1 ≤ n ∧ a n = v) := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  have b : i < k+2 := by simpa only [length_terms] using hi
  refine ⟨i+1,by omega,?_⟩
  rw [a_eq k (i+1) (by omega) (by omega)]
  simpa only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] using he

private theorem persist {u v x : ℕ} (hu : u ≤ v) (hx : x ∈ terms u) : x ∈ terms v := by
  induction v,hu using Nat.le_induction with
  | base => exact hx
  | succ v h ih => exact List.mem_append_left _ ih

private theorem stable_prefix (m : ℕ) : ∃ K : ℕ, ∀ v ≤ m, (∃ n : ℕ, 1 ≤ n ∧ a n = v) → v ∈ terms K := by
  induction m with
  | zero =>
    by_cases h : (∃ n : ℕ, 1 ≤ n ∧ a n = 0)
    · obtain ⟨n,hn,he⟩ := h
      exact ⟨n,fun v hv _ => by
        obtain rfl : v=0 := by omega
        exact he ▸ mem_terms n n hn (by omega)⟩
    · refine ⟨0,fun v hv hs => ?_⟩
      obtain rfl : v=0 := by omega
      exact (h hs).elim
  | succ m ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases h : (∃ n : ℕ, 1 ≤ n ∧ a n = (m+1))
    · obtain ⟨n,hn,he⟩ := h
      refine ⟨max K n,fun v hv hs => ?_⟩
      rcases eq_or_lt_of_le hv with eq|lt
      · subst v
        exact he ▸ mem_terms (max K n) n hn (by omega)
      · exact persist (le_max_left _ _) (hK v (by omega) hs)
    · refine ⟨K,fun v hv hs => hK v ?_ hs⟩
      by_contra! hh
      obtain rfl : v=m+1 := by omega
      exact h hs

private theorem last_eq (k : ℕ) : (terms k).getLastD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => rw [show k+1+2=k+3 by omega, a_add_three, terms_succ]; simp

/-- An omitted positive value has only bounded admissible predecessors among all values ever seen. -/
theorem forcing {m : ℕ} (hm : 0 < m) (visits : ∀ B : ℕ, ∃ x : ℕ, B < x ∧ (∃ n : ℕ, 1 ≤ n ∧ a n = x) ∧ (∀ p : ℕ, p.Prime → p ∣ x + m → p ∣ m)) :
    (∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  by_contra missing
  obtain ⟨K,hK⟩ := stable_prefix m
  obtain ⟨x,hx,⟨n,hn,he⟩,ok⟩ := visits ((terms K).toFinset.sup id)
  have late : K+2 < n := by
    by_contra! small
    have mem : x ∈ (terms K).toFinset := List.mem_toFinset.mpr (he ▸ mem_terms K n hn small)
    have le := Finset.le_sup (f:=id) mem
    change x ≤ _ at le
    omega
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have admissible : m ∈ {v : ℕ | 0 < v ∧ v ∉ terms k ∧ (∀ p : ℕ, p.Prime → p ∣ ((terms k).getLastD 0) + v → p ∣ v)} := by
    exact ⟨hm,fun h => missing (from_mem h), by rwa [last_eq,he]⟩
  have bound : next (terms k) ≤ m := Nat.sInf_le admissible
  have fresh : next (terms k) ∉ terms k :=
    (Nat.sInf_mem (Set.nonempty_of_mem admissible)).2.1
  have occurs : (∃ n : ℕ, 1 ≤ n ∧ a n = (next (terms k))) := ⟨k+3,by omega,a_add_three k⟩
  exact fresh (persist (by omega : K ≤ k) (hK _ bound occurs))

/-- Multiplying m by q^e-1 gives an admissible predecessor whenever q divides m. -/
theorem powers_allowed {m q e : ℕ} (hq : 0 < q) (div : q ∣ m) :
    (∀ p : ℕ, p.Prime → p ∣ (m*(q^e-1)) + m → p ∣ m) := by
  have pos : 1 ≤ q^e := Nat.pow_pos hq
  have sum : m*(q^e-1)+m=m*q^e := by
    conv_rhs => rw [← Nat.sub_add_cancel pos]
    rw [Nat.mul_add,Nat.mul_one]
  intro p hp h
  rw [sum] at h
  exact (hp.dvd_mul.mp h).elim id (fun d => dvd_trans (hp.dvd_of_dvd_pow d) div)

/-- Coverage of large multiples of d forces the appearance of every target m
having a divisor q > 1 coprime to d. -/
theorem lift_multiple {d T m q : ℕ} (hd : 0 < d) (hm : 0 < m) (hq : 1 < q)
    (div : q ∣ m) (cop : q.Coprime d)
    (cover : ∀ x : ℕ, T < x → d ∣ x → (∃ n : ℕ, 1 ≤ n ∧ a n = x)) : (∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  apply forcing hm
  intro B
  let k := T+B+2
  let e := d.totient*k
  have hp : 1 ≤ d.totient := Nat.totient_pos.mpr hd
  have high : k ≤ e := Nat.le_mul_of_pos_left k hp
  have bigger : e < q^e := Nat.lt_pow_self hq
  have hm1 : q^e-1 ≤ m*(q^e-1) := Nat.le_mul_of_pos_left _ hm
  have expmod : q^e ≡ 1 [MOD d] := by
    simpa only [e,pow_mul,one_pow] using (Nat.ModEq.pow_totient cop).pow k
  have dvd : d ∣ q^e-1 := expmod.symm.dvd'
  refine ⟨m*(q^e-1),?_,cover _ ?_ (dvd_mul_of_dvd_right dvd m),powers_allowed (by omega) div⟩ <;>
    dsimp [k] at high <;> omega

/-- It suffices to visit the tail of the multiples of any single positive d.
The auxiliary modulus d*m+1 allows every target m to be reached in two applications. -/
theorem cover_iff (d : ℕ) (hd : 0 < d) :
    OMA.R_oeis_a359256_R1.H2 ↔ ∃ T : ℕ, ∀ x : ℕ, T < x → d ∣ x → (∃ n : ℕ, 1 ≤ n ∧ a n = x) := by
  constructor
  · intro all
    exact ⟨0,fun x hx _ => all x hx⟩
  rintro ⟨T,cover⟩ m hm
  rcases eq_or_lt_of_le hm with eq | big
  · subst m
    exact ⟨1,by omega,a_one⟩
  let r := d*m+1
  have hr : 1 < r := by dsimp [r]; nlinarith
  have rcop : r.Coprime d := (Nat.coprime_mul_left_add_left 1 d m).2 (Nat.coprime_one_left _)
  have mcop : m.Coprime r := (Nat.coprime_mul_right_add_right m 1 d).2 (Nat.coprime_one_right _)
  have second : ∀ y : ℕ, 0 < y → r ∣ y → (∃ n : ℕ, 1 ≤ n ∧ a n = y) :=
    fun y hy hdiv => lift_multiple hd hy hr hdiv rcop cover
  exact lift_multiple (by omega : 0 < r) hm big (dvd_refl m) mcop second

end OMA.R_oeis_a359256_R1_H2_R2

namespace OMA.R_oeis_a359256_R1_H2_R2

/-- Increasing the exponent of the cardinality bound adds one fresh prime. -/
private theorem pack (k : ℕ) :
    ∃ D : ℕ, 1 < D ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ S : Finset ℕ, t ^ k ≤ S.card ∧
        ∀ u ∈ S, 1 < u ∧ u ≤ D ^ t ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∣ D := by
  induction k with
  | zero =>
    refine ⟨2, by decide, ?_⟩
    intro t ht
    refine ⟨{2}, by simp, ?_⟩
    intro u hu
    have hu2 : u = 2 := Finset.mem_singleton.mp hu
    subst u
    exact ⟨by decide, Nat.le_self_pow (by omega : t ≠ 0) 2, fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨D, hD, hpack⟩ := ih
    obtain ⟨q, hqD, hq⟩ := Nat.exists_infinite_primes (D + 1)
    have hqND : ¬ q ∣ D := by
      intro hd
      have h := Nat.le_of_dvd (show 0 < D by omega) hd
      omega
    refine ⟨D * q, hD.trans_le (Nat.le_mul_of_pos_right D hq.pos), ?_⟩
    intro t ht
    obtain ⟨S, hcard, hS⟩ := hpack t ht
    let pairs := S ×ˢ Finset.range t
    let f : ℕ × ℕ → ℕ := fun x => x.1 * q ^ x.2
    have exponent (u i : ℕ) (hu : u ∈ S) : (u * q ^ i).factorization q = i := by
      obtain ⟨hu1, _, hdiv⟩ := hS u hu
      have hqNu : ¬ q ∣ u := fun h => hqND (hdiv q hq h)
      rw [Nat.factorization_mul (show u ≠ 0 by omega) (pow_ne_zero i hq.ne_zero),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqNu,
        Nat.factorization_pow_self hq, zero_add]
    have hinj : Set.InjOn f (↑pairs : Set (ℕ × ℕ)) := by
      rintro ⟨u, i⟩ hu ⟨v, j⟩ hv heq
      change (u, i) ∈ S ×ˢ Finset.range t at hu
      change (v, j) ∈ S ×ˢ Finset.range t at hv
      have huS : u ∈ S := (Finset.mem_product.mp hu).1
      have hvS : v ∈ S := (Finset.mem_product.mp hv).1
      change u * q ^ i = v * q ^ j at heq
      have hij : i = j := by
        calc
          i = (u * q ^ i).factorization q := (exponent u i huS).symm
          _ = (v * q ^ j).factorization q :=
            congrArg (fun z : ℕ => z.factorization q) heq
          _ = j := exponent v j hvS
      subst j
      have huv : u = v := mul_right_cancel₀ (pow_ne_zero i hq.ne_zero) heq
      subst v
      rfl
    refine ⟨pairs.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj]
      change t ^ (k + 1) ≤ (S ×ˢ Finset.range t).card
      rw [Finset.card_product, Finset.card_range, pow_succ]
      exact Nat.mul_le_mul_right t hcard
    · intro z hz
      obtain ⟨⟨u, i⟩, hx, rfl⟩ := Finset.mem_image.mp hz
      change (u, i) ∈ S ×ˢ Finset.range t at hx
      obtain ⟨hu, hi⟩ := Finset.mem_product.mp hx
      obtain ⟨hu1, huD, hdiv⟩ := hS u hu
      have hit : i ≤ t := (Finset.mem_range.mp hi).le
      change 1 < u * q ^ i ∧ u * q ^ i ≤ (D * q) ^ t ∧
        ∀ p : ℕ, p.Prime → p ∣ u * q ^ i → p ∣ D * q
      refine ⟨hu1.trans_le (Nat.le_mul_of_pos_right u (Nat.pow_pos hq.pos)), ?_, ?_⟩
      · rw [mul_pow]
        exact Nat.mul_le_mul huD (Nat.pow_le_pow_right hq.pos hit)
      · intro p hp hd
        rcases hp.dvd_mul.mp hd with hd | hd
        · exact dvd_trans (hdiv p hp hd) (Nat.dvd_mul_right D q)
        · exact dvd_trans (hp.dvd_of_dvd_pow hd) (Nat.dvd_mul_left q D)

end OMA.R_oeis_a359256_R1_H2_R2

namespace OMA.R_oeis_a359256_R1_H2_R2

open OMA.S_oeis_a359256

/-- At arbitrarily large scales in each base, omitted positive multiples of
some fixed modulus are covered by polynomially many intervals. Each interval
lies in the scale window and contains no seen multiple of that modulus. -/
def H1 : Prop :=
  ∃ d k : ℕ, 0 < d ∧ ∀ B : ℕ, 1 < B → ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
    ∃ I : Finset (ℕ × ℕ), I.card ≤ t ^ k ∧
      (∀ i ∈ I, 0 < i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ B ^ (4 * t) ∧
        ∀ x : ℕ, d ∣ x → i.1 ≤ x → x ≤ i.2 → ¬ (∃ n : ℕ, 1 ≤ n ∧ a n = x)) ∧
      ∀ x : ℕ, 0 < x → d ∣ x → x ≤ B ^ (4 * t) →
        (¬ (∃ n : ℕ, 1 ≤ n ∧ a n = x)) → ∃ i ∈ I, i.1 ≤ x ∧ x ≤ i.2

/-- In each base and for each fixed modulus, sufficiently large scale windows
have a seen multiple in every interval whose endpoint difference is at least
the square root of the window bound. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ B : ℕ, 1 < B → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∀ l r : ℕ, 0 < l → r ≤ B ^ (4 * t) → l + B ^ (2 * t) ≤ r →
      ∃ x : ℕ, d ∣ x ∧ l ≤ x ∧ x ≤ r ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = x

theorem main : H1 → H2 → OMA.R_oeis_a359256_R1.H2 := by
  classical
  rintro ⟨d, k, hd, cover⟩ gaps
  obtain ⟨D, hD, hpack⟩ := pack (k + 1)
  apply (cover_iff (d * D) (Nat.mul_pos hd (by omega))).mpr
  refine ⟨1, ?_⟩
  intro m hm hprod
  have hm0 : 0 < m := by omega
  have hdm : d ∣ m := dvd_trans (Nat.dvd_mul_right d D) hprod
  have hDm : D ∣ m := dvd_trans (Nat.dvd_mul_left D d) hprod
  have hDm_le : D ≤ m := Nat.le_of_dvd hm0 hDm
  apply forcing hm0
  intro V
  obtain ⟨T, hgap⟩ := gaps d hd m hm
  obtain ⟨t, ht, I, hIcard, hI, hcover⟩ := cover m hm (T + V + 3)
  obtain ⟨S, hScard, hS⟩ := hpack t (by omega)
  let A := m ^ (2 * t)
  let x (u : ℕ) := m * (A * u - 1)
  have hA : 0 < A := Nat.pow_pos hm0
  have hAu (u : ℕ) (hu : u ∈ S) : 1 ≤ A * u :=
    Nat.mul_pos hA (by have := (hS u hu).1; omega)
  have high (u : ℕ) (hu : u ∈ S) : V < x u := by
    have htPow : t < m ^ t := Nat.lt_pow_self hm
    have hpow : m ^ t ≤ A := Nat.pow_le_pow_right hm0 (by omega)
    have hmul : A ≤ A * u := Nat.le_mul_of_pos_right A (by have := (hS u hu).1; omega)
    have hle : A * u - 1 ≤ x u := Nat.le_mul_of_pos_left _ hm0
    omega
  have bounded (u : ℕ) (hu : u ∈ S) : x u ≤ m ^ (4 * t) := by
    have hmPow : m ≤ m ^ t := by
      simpa only [pow_one] using Nat.pow_le_pow_right hm0 (show 1 ≤ t by omega)
    have huPow : u ≤ m ^ t := (hS u hu).2.1.trans (Nat.pow_le_pow_left hDm_le t)
    calc
      x u ≤ m ^ t * (A * m ^ t) :=
        Nat.mul_le_mul hmPow ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left A huPow))
      _ = m ^ (t + (2 * t + t)) := by simp only [A, pow_add]
      _ = m ^ (4 * t) := by rw [show t + (2 * t + t) = 4 * t by omega]
  have admissible (u : ℕ) (hu : u ∈ S) : (∀ p : ℕ, p.Prime → p ∣ (x u) + m → p ∣ m) := by
    have hsum : x u + m = m * (A * u) := by
      change m * (A * u - 1) + m = m * (A * u)
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (hAu u hu)]
    intro p hp hpd
    rw [hsum] at hpd
    rcases hp.dvd_mul.mp hpd with hpm | hprod
    · exact hpm
    rcases hp.dvd_mul.mp hprod with hpA | hpu
    · exact hp.dvd_of_dvd_pow (show p ∣ m ^ (2 * t) from hpA)
    · exact dvd_trans ((hS u hu).2.2 p hp hpu) hDm
  have apart (u v : ℕ) (hu : u ∈ S) (huv : u < v) : x u + A ≤ x v := by
    have hstep : A * u + A ≤ A * v := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left A (by omega)
    have hpos := hAu u hu
    have hsub : (A * u - 1) + A ≤ A * v - 1 := by omega
    calc
      x u + A ≤ x u + m * A :=
        Nat.add_le_add (Nat.le_refl _) (Nat.le_mul_of_pos_left A hm0)
      _ = m * ((A * u - 1) + A) := by simp only [x, Nat.mul_add]
      _ ≤ x v := Nat.mul_le_mul_left m hsub
  have short (i : ℕ × ℕ) (hi : i ∈ I) : i.2 < i.1 + A := by
    obtain ⟨hpos, _, hbound, hfree⟩ := hI i hi
    by_contra! hwide
    obtain ⟨y, hyDiv, hyl, hyr, hySeen⟩ :=
      hgap t (by omega) i.1 i.2 hpos hbound hwide
    exact hfree y hyDiv hyl hyr hySeen
  by_contra nobody
  have choices (u : ℕ) (hu : u ∈ S) : ∃ i ∈ I, i.1 ≤ x u ∧ x u ≤ i.2 := by
    have hxpos : 0 < x u := (Nat.zero_le V).trans_lt (high u hu)
    exact hcover (x u) hxpos (dvd_mul_of_dvd_left hdm _) (bounded u hu)
      (fun hseen => nobody ⟨x u, high u hu, hseen, admissible u hu⟩)
  let f (u : ℕ) : ℕ × ℕ :=
    if h : u ∈ S then Classical.choose (choices u h) else (0, 0)
  have hf (u : ℕ) (hu : u ∈ S) : f u ∈ I ∧ (f u).1 ≤ x u ∧ x u ≤ (f u).2 := by
    simpa only [f, dif_pos hu] using Classical.choose_spec (choices u hu)
  have maps : Set.MapsTo f (↑S : Set ℕ) (↑I : Set (ℕ × ℕ)) :=
    fun u hu => (hf u hu).1
  have injective : Set.InjOn f (↑S : Set ℕ) := by
    intro u hu v hv heq
    obtain ⟨hi, hul, hur⟩ := hf u hu
    obtain ⟨_, hvl, hvr⟩ := hf v hv
    rw [← heq] at hvl hvr
    have hshort := short (f u) hi
    rcases lt_trichotomy u v with huv | huv | huv
    · have hsep := apart u v hu huv
      omega
    · exact huv
    · have hsep := apart v u hv huv
      omega
  have hcard := (Finset.card_le_card_of_injOn f maps injective).trans hIcard
  have htk : 0 < t ^ k := Nat.pow_pos (by omega)
  have hgrow : t ^ k < t ^ (k + 1) := by
    calc
      t ^ k = t ^ k * 1 := (Nat.mul_one _).symm
      _ < t ^ k * t := Nat.mul_lt_mul_of_pos_left (by omega) htk
      _ = t ^ (k + 1) := (pow_succ t k).symm
  exact (not_lt_of_ge (hScard.trans hcard)) hgrow

end OMA.R_oeis_a359256_R1_H2_R2
