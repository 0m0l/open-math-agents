import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Smart-turtle
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,1,true),(5,6,true),(11,2,true),(13,1,true),(73,1,false)] 75 2 (10^21)


namespace W73

private theorem slotsExtra {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs)
    (hc : ∀ s ∈ slots, s.2.2 = true ∨ s.1 = 73) :
    ∃ r : ℕ, (xs.map fun (p,e) => p ^ e).prod =
      (slots.map fun s => s.1 ^ s.2.1).prod * 73^r := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | @cons s x _ _ hs _ ih =>
    obtain ⟨r, hr⟩ := ih fun a ha => hc a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons, List.prod_cons, hr]
    rw [← hs.2.1]
    rcases hc s (by simp) with fixed | prime
    · exact ⟨r, by rw [hs.2.2.2 fixed, mul_assoc]⟩
    · refine ⟨x.2 - s.2.1 + r, ?_⟩
      rw [prime, pow_add, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hs.2.2.1]

theorem extract (xs ys : List (ℕ × ℕ))
    (h : List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        ([(3,1,true),(5,6,true),(11,2,true),(13,1,true),(73,1,false)] :
          List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 75) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 75 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 5382609375*x*y ∣ n ∧
      (n ≠ 5382609375*x*y → 5382609375*73 ∣ n ∨ 5382609375*x*y*x ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  obtain ⟨r, base⟩ : ∃ r : ℕ, (xs.map fun (p,e) => p ^ e).prod = 5382609375 * 73^r :=
    slotsExtra hx (by decide)
  refine ⟨x.1, y.1, start, by omega, px, py, ?_⟩
  rw [List.map_append, List.prod_append, base]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have expand : 5382609375 * 73^r * (x.1^x.2 * y.1^y.2) =
      5382609375*x.1*y.1 * (73^r * (x.1^(x.2-1) * y.1^(y.2-1))) := by
    rw [mul_assoc 5382609375 x.1 y.1, Nat.mul_mul_mul_comm 5382609375 (x.1 * y.1),
      Nat.mul_mul_mul_comm x.1 y.1, ← pow_succ', ← pow_succ',
      Nat.sub_add_cancel ex, Nat.sub_add_cancel ey]
  refine ⟨⟨_, expand⟩, ?_⟩
  intro ne
  cases r with
  | succ r =>
    left
    rw [pow_succ', ← mul_assoc 5382609375]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  | zero =>
    right
    rw [expand, pow_zero, one_mul] at ne ⊢
    apply Nat.mul_le_mul_left
    by_cases e : x.2 = 1
    · have h : 2 ≤ y.2 := by
        by_contra! h
        exact ne (by rw [e, show y.2 = 1 by omega]; simp)
      rw [e, Nat.sub_self, pow_zero, one_mul]
      have b := Nat.pow_le_pow_right py.pos (show 1 ≤ y.2 - 1 by omega)
      rw [pow_one] at b
      exact Nat.le_trans (by omega : x.1 ≤ y.1) b
    · have b := Nat.pow_le_pow_right px.pos (show 1 ≤ x.2 - 1 by omega)
      rw [pow_one] at b
      exact b.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos py.pos))

end W73

namespace W73

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaMul {a b u v : ℕ} (ha : sigma 1 a = u) (hb : sigma 1 b = v)
    (cop : Nat.Coprime a b) : sigma 1 (a*b) = u*v := by
  rw [isMultiplicative_sigma.map_mul_of_coprime cop, ha, hb]

private theorem sigmaCore : sigma 1 (3*5^6*11^2*13) = 145466888 := by
  have h5 : sigma 1 (5^6) = 19531 := by
    rw [sigma_one_apply_prime_pow (i := 6) (by decide : Nat.Prime 5)]
    decide +kernel
  have h11 : sigma 1 (11^2) = 133 := by
    rw [sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 11)]
    decide +kernel
  exact sigmaMul (sigmaMul (sigmaMul (sigmaPrime (by decide : Nat.Prime 3))
    h5 (by decide)) h11 (by decide)) (sigmaPrime (by decide : Nat.Prime 13)) (by decide)

theorem sigmaBase : sigma 1 5382609375 = 10764549712 := by
  have h := sigmaMul sigmaCore (sigmaPrime (by decide : Nat.Prime 73)) (by decide)
  norm_num at h
  exact h

private theorem abundantOfSigma {n s : ℕ} (hs : sigma 1 n = s) (high : 2*n < s) :
    ¬ n.Deficient := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient
  omega

theorem noExtra : ¬ (5382609375*73).Deficient := by
  have h73 : sigma 1 (73^2) = 5403 := by
    rw [sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 73)]
    decide +kernel
  have h := sigmaMul sigmaCore h73 (by decide)
  norm_num at h
  rw [show (5382609375*73 : ℕ) = 392930484375 by decide]
  exact abundantOfSigma h (by decide)

private theorem coprimeBase {p : ℕ} (hp : 75 ≤ p) (pp : p.Prime) :
    Nat.Coprime 5382609375 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 73) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (5382609375 : ℕ) = 3*5^6*11^2*13*73 by decide]
  exact ((((aux 3 (by decide) (by decide)).mul_left
    ((aux 5 (by decide) (by decide)).pow_left 6)).mul_left
    ((aux 11 (by decide) (by decide)).pow_left 2)).mul_left
    (aux 13 (by decide) (by decide))).mul_left (aux 73 (by decide) (by decide))

private theorem sigmaOne {x : ℕ} (hx : 75 ≤ x) (px : x.Prime) :
    sigma 1 (5382609375*x) = 10764549712*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 75 ≤ x) (px : x.Prime) (hd : (5382609375*x).Deficient) :
    16091 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  have h : 16090 ≤ x := by omega
  by_contra! small
  have : x = 16090 := by omega
  rw [this] at px
  norm_num at px

theorem sigmaAll {x y : ℕ} (hx : 75 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (5382609375*x*y) = 10764549712*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 75 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W73

namespace W73

private def scan : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && scan n f

private theorem scan_ok {n i : ℕ} {f : ℕ → Bool} (h : scan n f = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.1
    · exact ih h.2 lt

-- With excess 2e, the product (334519x - 5382274856)(334519y - 5382274856)
-- equals 28970683098732375000 - 334519e.
private def admissible (x e : ℕ) : Bool :=
  (28970683098732375000 - 334519*e) % (334519*x - 5382274856) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 127 (fun i => scan 127 (fun j =>
      scan 5 (fun k => admissible (16091 + (127*i+j)) (k+1)))) = true := by
  decide +kernel

private theorem excludeSmall {x y e : ℕ} (hx : 16091 ≤ x) (hy : x < y)
    (hu : x < 32180) (ep : 0 < e) (es : e ≤ 5)
    (eq : 10764549712*(x+1)*(y+1) = 2*(5382609375*x*y)+2*e) : False := by
  let a := 334519*x - 5382274856
  let b := 334519*y - 5382274856
  have lo : 5382274856 ≤ 334519*x :=
    le_trans (by decide : 5382274856 ≤ 334519*16091) (Nat.mul_le_mul_left _ hx)
  have ha : a + 5382274856 = 334519*x := Nat.sub_add_cancel lo
  have hb : b + 5382274856 = 334519*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 28970683098732375000 - 334519*e = a*b := by
    have prod := congrArg₂ (· * ·) ha hb
    have h : 28970683098732375000 = a*b + 334519*e := by
      nlinarith only [ha, hb, prod, eq]
    exact Nat.sub_eq_of_eq_add h
  have test := scan_ok (scan_ok (scan_ok checked (show (x-16091)/127 < 127 by omega))
    (show (x-16091)%127 < 127 by omega)) (show e-1 < 5 by omega)
  rw [show 16091 + (127*((x-16091)/127)+(x-16091)%127) = x by omega,
    Nat.sub_add_cancel ep] at test
  have bad : (28970683098732375000 - 334519*e) % a = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change ((28970683098732375000 - 334519*e) % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 16091 ≤ x) (hxy : x<y) (_h : 5382609375*x*y < 10^21)
    (ep : 0<E) (he : 10764549712*(x+1)*(y+1)=2*(5382609375*x*y)+E) :
    11 ≤ E ∧ E+11 ≤ 5381940337*(1+x+y) := by
  constructor
  · have hu : x < 32180 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := hxy
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have left : 2 ∣ 10764549712*(x+1)*(y+1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 10764549712) _) _
    rw [he] at left
    obtain ⟨e, rfl⟩ := (Nat.dvd_add_right (dvd_mul_right 2 (5382609375*x*y))).mp left
    exact excludeSmall hx hxy hu (by omega) (by omega) he
  · have large := Nat.mul_le_mul_right y hx
    have succ : x+1 ≤ y := hxy
    nlinarith only [large, he, succ, hx]

end W73
namespace W73

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 12*x+22 ≤ M)
    (hl : 11≤e) (hh : e+11≤M+x*5381940337) :
    ∃ a b : ℕ, (11 ≤ a ∧ a+11 ≤ M) ∧
    (b=0 ∨ (11≤b ∧ b+11≤5381940337) ∨ b=5381940337) ∧ e=a+x*b := by
  by_cases h : e+11≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*5381940337+11 ≤ e
  · exact ⟨e-x*5381940337,5381940337,by omega,by omega,by omega⟩
  let b := min ((e-11)/x) 5381940326
  have lo : 11 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 5381940326 := min_le_right _ _
  have le : x*b ≤ e-11 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+11*x+11 := by
    rcases min_choice ((e-11)/x) 5381940326 with h1|h1
    · have he := Nat.mod_add_div (e-11) x
      have hmod := Nat.mod_lt (e-11) hx
      unfold b
      rw [h1]
      omega
    · unfold b
      rw [h1]
      omega
  exact ⟨e-x*b,b,by omega,by omega,by omega⟩

theorem digits {x y e : ℕ} (hx : 0<x) (hxy : x<y) (hy : y ≤ 12000000)
    (hl : 11≤e) (hh : e+11≤5381940337*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (11≤a ∧ a+11≤5381940337) ∨ a=5381940337) ∧
      (b=0 ∨ (11≤b ∧ b+11≤5381940337) ∨ b=5381940337) ∧
      (c=0 ∨ (11≤c ∧ c+11≤5381940337) ∨ c=5381940337) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=5381940337+x*5381940337) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=5381940337) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W73

namespace W73

private theorem baseCoprimeTail {p : ℕ} (hp : 75 ≤ p) (pp : p.Prime) :
    Nat.Coprime 5382609375 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 73) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (5382609375 : ℕ) = 3*5*5*5*5*5*5*11*11*13*73 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem appendScaled {m d p a b : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hp : p.Prime) (cop : m.Coprime p)
    (ha : ∃ s : Finset ℕ, s ⊆ m.properDivisors ∧ ∑ i ∈ s, i = a)
    (hb : ∃ t : Finset ℕ, t ⊆ d.properDivisors ∧ ∑ i ∈ t, i = b) :
    ∃ u : Finset ℕ, u ⊆ (m*p).properDivisors ∧ ∑ i ∈ u, i = a + p*b := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have apart : Disjoint s (t.image (p * ·)) := by
    apply Finset.disjoint_left.mpr
    intro i his hit
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hit
    exact (hp.coprime_iff_not_dvd.mp cop.symm)
      ((dvd_mul_right p v).trans (Nat.mem_properDivisors.mp (hs his)).1)
  refine ⟨s ∪ t.image (p * ·), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨hdiv, lt⟩ := Nat.mem_properDivisors.mp (hs hi)
      exact ⟨hdiv.trans (dvd_mul_right m p), lt.trans_le (Nat.le_mul_of_pos_right m hp.pos)⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hdiv, lt⟩ := Nat.mem_properDivisors.mp (ht hv)
      rw [Nat.mul_comm p v]
      exact ⟨Nat.mul_dvd_mul (hdiv.trans hd) (dvd_refl p),
        Nat.mul_lt_mul_of_pos_right (lt.trans_le (Nat.le_of_dvd hm hd)) hp.pos⟩
  · rw [Finset.sum_union apart, Finset.sum_image, Finset.mul_sum]
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he

theorem combine {x y a b c : ℕ} (hx : 75 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 5382609375 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 5382609375 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 5382609375 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (5382609375*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (5382609375 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 75 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W73

namespace W73

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 5382609375 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 5382609375 % d = 0) (hs : d < 5382609375) : reachable d (d+e) := by
  obtain ⟨s, sup, bound, sum⟩ := h
  have fresh : d ∉ s := fun h => (not_le.mpr lt) (bound d h)
  refine ⟨insert d s, Finset.insert_subset
    (Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd, hs⟩) sup, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact (bound i hi).trans lt.le
  · rw [Finset.sum_insert fresh, sum]

private def validSeed (lim : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 5382609375 % d = 0) && validSeed (d-1) ds

private theorem seedSound {lim : ℕ} {ds : List ℕ} (hl : lim ≤ 55)
    (h : validSeed lim ds = true) : reachable lim ds.sum := by
  induction ds generalizing lim with
  | nil => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | cons d ds ih =>
    simp only [validSeed, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨pos, le, dvd⟩, rest⟩ := h
    obtain ⟨s, sup, bound, eq⟩ :=
      addDivisor (ih (show d-1 ≤ 55 by omega) rest) (show d-1 < d by omega) dvd (by omega)
    exact ⟨s, sup, fun i hi => (bound i hi).trans le, by rw [List.sum_cons, eq]⟩

private def seeds : List (List ℕ) := [
  [], [], [], [],
  [], [], [], [],
  [], [], [], [11],
  [11, 1], [13], [13, 1], [15],
  [15, 1], [13, 3, 1], [15, 3], [15, 3, 1],
  [15, 5], [15, 5, 1], [13, 5, 3, 1], [15, 5, 3],
  [15, 5, 3, 1], [25], [25, 1], [15, 11, 1],
  [25, 3], [25, 3, 1], [25, 5], [25, 5, 1],
  [15, 13, 3, 1], [33], [33, 1], [15, 11, 5, 3, 1],
  [33, 3], [33, 3, 1], [33, 5], [39],
  [39, 1], [33, 5, 3], [39, 3], [39, 3, 1],
  [39, 5], [39, 5, 1], [33, 13], [39, 5, 3],
  [39, 5, 3, 1], [33, 15, 1], [39, 11], [39, 11, 1],
  [39, 13], [39, 13, 1], [39, 15], [55],
  [55, 1], [39, 15, 3], [55, 3], [55, 3, 1],
  [55, 5], [55, 5, 1], [39, 15, 5, 3], [55, 5, 3],
  [55, 5, 3, 1], [39, 25, 1], [55, 11], [55, 11, 1],
  [55, 13], [55, 13, 1], [55, 15], [55, 15, 1],
  [55, 13, 3, 1], [55, 15, 3], [55, 15, 3, 1], [55, 15, 5],
  [55, 15, 5, 1], [55, 13, 5, 3, 1], [55, 15, 5, 3], [55, 15, 5, 3, 1],
  [55, 25], [55, 25, 1], [55, 15, 11, 1], [55, 25, 3],
  [55, 25, 3, 1], [55, 25, 5], [55, 25, 5, 1], [55, 15, 13, 3, 1],
  [55, 33], [55, 33, 1], [55, 15, 11, 5, 3, 1], [55, 33, 3],
  [55, 33, 3, 1], [55, 33, 5], [55, 39], [55, 39, 1],
  [55, 33, 5, 3], [55, 39, 3], [55, 39, 3, 1], [55, 39, 5],
  [55, 39, 5, 1], [55, 33, 13], [55, 39, 5, 3], [55, 39, 5, 3, 1],
  [55, 33, 15, 1], [55, 39, 11], [55, 39, 11, 1], [55, 39, 13],
  [55, 39, 13, 1], [55, 39, 15], [55, 39, 15, 1], [55, 39, 13, 3, 1],
  [55, 39, 15, 3], [55, 39, 15, 3, 1], [55, 39, 15, 5], [55, 39, 15, 5, 1],
  [55, 39, 13, 5, 3, 1], [55, 39, 15, 5, 3], [55, 39, 15, 5, 3, 1], [55, 39, 25],
  [55, 39, 25, 1], [55, 39, 15, 11, 1], [55, 39, 25, 3], [55, 39, 25, 3, 1],
  [55, 39, 25, 5], [55, 39, 25, 5, 1], [55, 39, 15, 13, 3, 1], [55, 39, 33],
  [55, 39, 33, 1], [55, 39, 15, 11, 5, 3, 1], [55, 39, 33, 3], [55, 39, 33, 3, 1],
  [55, 39, 33, 5], [55, 39, 33, 5, 1], [55, 39, 25, 15], [55, 39, 33, 5, 3],
  [55, 39, 33, 5, 3, 1], [55, 39, 25, 15, 3], [55, 39, 33, 11], [55, 39, 33, 11, 1],
  [55, 39, 33, 13], [55, 39, 33, 13, 1], [55, 39, 33, 15], [55, 39, 33, 15, 1],
  [55, 39, 33, 13, 3, 1], [55, 39, 33, 15, 3], [55, 39, 33, 15, 3, 1], [55, 39, 33, 15, 5],
  [55, 39, 33, 15, 5, 1], [55, 39, 33, 13, 5, 3, 1], [55, 39, 33, 15, 5, 3], [55, 39, 33, 15, 5, 3, 1],
  [55, 39, 33, 25], [55, 39, 33, 25, 1], [55, 39, 33, 15, 11, 1], [55, 39, 33, 25, 3],
  [55, 39, 33, 25, 3, 1], [55, 39, 33, 25, 5], [55, 39, 33, 25, 5, 1], [55, 39, 33, 15, 13, 3, 1],
  [55, 39, 33, 25, 5, 3], [55, 39, 33, 25, 5, 3, 1], [55, 39, 33, 15, 11, 5, 3, 1], [55, 39, 33, 25, 11],
  [55, 39, 33, 25, 11, 1], [55, 39, 33, 25, 13], [55, 39, 33, 25, 13, 1], [55, 39, 33, 25, 15],
  [55, 39, 33, 25, 15, 1], [55, 39, 33, 25, 13, 3, 1], [55, 39, 33, 25, 15, 3], [55, 39, 33, 25, 15, 3, 1],
  [55, 39, 33, 25, 15, 5], [55, 39, 33, 25, 15, 5, 1], [55, 39, 33, 25, 13, 5, 3, 1], [55, 39, 33, 25, 15, 5, 3],
  [55, 39, 33, 25, 15, 5, 3, 1], [55, 39, 33, 25, 13, 11, 1], [55, 39, 33, 25, 15, 11], [55, 39, 33, 25, 15, 11, 1],
  [55, 39, 33, 25, 15, 13], [55, 39, 33, 25, 15, 13, 1], [55, 39, 33, 25, 15, 11, 3, 1], [55, 39, 33, 25, 15, 13, 3],
  [55, 39, 33, 25, 15, 13, 3, 1], [55, 39, 33, 25, 15, 13, 5], [55, 39, 33, 25, 15, 13, 5, 1], [55, 39, 33, 25, 15, 11, 5, 3, 1],
  [55, 39, 33, 25, 15, 13, 5, 3], [55, 39, 33, 25, 15, 13, 5, 3, 1], [], [],
  [], [], [], [],
  [], [], [], [],
  [55, 39, 33, 25, 15, 13, 11, 5, 3, 1]]

private def inWindow (t e : ℕ) : Prop :=
  e = 0 ∨ (11 ≤ e ∧ e+11 ≤ t) ∨ e = t

private def covered (lim t : ℕ) : Prop :=
  ∀ e, inWindow t e → reachable lim e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem initialCover : covered 55 200 := by
  have check : ∀ i : Fin 201, (i.val = 0 ∨ (11 ≤ i.val ∧ i.val+11 ≤ 200) ∨ i.val = 200) →
      let ds := seeds[i.val]?.getD []
      validSeed 55 ds = true ∧ ds.sum = i.val := by decide +kernel
  intro e he
  unfold inWindow at he
  obtain ⟨h, eq⟩ := check ⟨e, by omega⟩ he
  have cert := seedSound (by decide : 55 ≤ 55) h
  rw [eq] at cert
  exact cert

private def grow (lo t : ℕ) : List ℕ → Bool
  | [] => decide (t = 5381940337)
  | d :: ds => decide (lo < d ∧ d < 5382609375 ∧ 5382609375 % d = 0 ∧ d+21 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 5381940337 := by
  induction ds generalizing lo t with
  | nil =>
    simp only [grow, decide_eq_true_eq] at hg
    exact ⟨lo, hg ▸ h⟩
  | cons d ds ih =>
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨lt, small, dvd, gap⟩, rest⟩ := hg
    refine ih (lo := d) (t := d+t) ?_ rest
    intro e he
    unfold inWindow at he
    by_cases low : e+11 ≤ t
    · obtain ⟨s, sup, bound, eq⟩ := h e (by unfold inWindow; omega)
      exact ⟨s, sup, fun i hi => (bound i hi).trans lt.le, eq⟩
    · have sub := h (e-d) (by unfold inWindow; omega)
      have ext := addDivisor sub lt dvd small
      rwa [Nat.add_sub_of_le (show d ≤ e by omega)] at ext

private def tailDivisors : List ℕ := [
  65, 73, 75, 121, 125, 143, 165, 195, 219,
  275, 325, 363, 365, 375, 429, 605, 625, 715,
  803, 825, 949, 975, 1095, 1375, 1573, 1625, 1815,
  1825, 1875, 2145, 2409, 2847, 3025, 3125, 3575, 4015,
  4125, 4719, 4745, 4875, 5475, 6875, 7865, 8125, 8833,
  9075, 9125, 9375, 10439, 10725, 12045, 14235, 15125, 15625,
  17875, 20075, 20625, 23595, 23725, 24375, 26499, 27375, 31317,
  34375, 39325, 40625, 44165, 45375, 45625, 46875, 52195, 53625,
  60225, 71175, 75625, 89375, 100375, 103125, 114829, 117975, 118625,
  121875, 132495, 136875, 156585, 171875, 196625, 203125, 220825, 226875,
  228125, 260975, 268125, 301125, 344487, 355875, 378125, 446875, 501875,
  515625, 574145, 589875, 593125, 609375, 662475, 684375, 782925, 983125,
  1104125, 1134375, 1140625, 1304875, 1340625, 1505625, 1722435, 1779375, 1890625,
  2234375, 2509375, 2870725, 2949375, 2965625, 3312375, 3421875, 3914625, 4915625,
  5520625, 5671875, 6524375, 6703125, 7528125, 8612175, 8896875, 12546875, 14353625,
  14746875, 14828125, 16561875, 19573125, 24578125, 27603125, 32621875, 37640625, 43060875,
  44484375, 71768125, 73734375, 82809375, 97865625, 138015625, 163109375, 215304375, 358840625,
  414046875, 489328125, 1076521875, 1794203125]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (11≤e ∧ e+11≤5381940337) ∨ e=5381940337) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 5382609375 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 55 200 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W73

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys h _ n hn hw hdef
  obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W73.extract xs ys h
  have le : 5382609375*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
  have lt : 5382609375*x < n := by
    have hp : 0 < 5382609375*x := Nat.mul_pos (by decide) px.pos
    apply lt_of_lt_of_le _ le
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
  have lo := W73.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
  have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 5382609375 lo)
  have top := le.trans_lt hn
  have hy : y ≤ 12000000 := by omega
  have eq : n=5382609375*x*y := by
    by_contra ne
    rcases big ne with hd | huge
    · have lt73 : 5382609375*73 < n := by omega
      exact W73.noExtra (hdef _ (Nat.mem_properDivisors.mpr ⟨hd, lt73⟩))
    · change 5382609375*x*y*x ≤ n at huge
      have minprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5382609375 lo) (lo.trans hxy.le)) lo
      omega
  rw [eq] at hw
  let N := 5382609375*x*y
  let E := (∑ d ∈ N.properDivisors, d) - N
  have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  have ss := W73.sigmaAll hx hxy px py
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
  have he : 10764549712*(x+1)*(y+1) = 2*N+E := by
    rw [← ss]
    change (∑ d ∈ N.properDivisors, d)+N = _
    unfold E
    omega
  obtain ⟨l,u⟩ := W73.excess lo hxy top ep he
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := W73.digits px.pos hxy hy l u
  obtain ⟨s,sub,sum⟩ := W73.combine hx hxy px py (W73.baseCover a ha)
    (W73.baseCover b hb) (W73.baseCover c hc)
  rw [← e] at sum
  apply hw.2
  refine ⟨hw.1.pos, N.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have tot := Finset.sum_sdiff (f := fun d : ℕ => d) sub
  rw [sum] at tot
  change (∑ d ∈ N.properDivisors \ s, d) = N
  change (∑ d ∈ N.properDivisors \ s, d) + E = ∑ d ∈ N.properDivisors, d at tot
  unfold E at tot
  omega
