import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @Smart-turtle
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (7, 1, true), (11, 1, true), (13, 2, true), (17, 1, false), (23, 1, false), (179, 1, false)] 181 2 (10 ^ 21)


namespace W179

private theorem slotsExtra {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs)
    (hc : ∀ s ∈ slots, s.2.2 = true ∨ s.1 = 17 ∨ s.1 = 23 ∨ s.1 = 179) :
    ∃ r : ℕ, (xs.map fun (p,e) => p ^ e).prod =
      (slots.map fun s => s.1 ^ s.2.1).prod * r ∧
      (r = 1 ∨ 17 ∣ r ∨ 23 ∣ r ∨ 179 ∣ r) := by
  induction h with
  | nil => exact ⟨1, rfl, Or.inl rfl⟩
  | @cons s x _ _ hs _ ih =>
    obtain ⟨r, hr, hprime⟩ := ih fun a ha => hc a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons, List.prod_cons, hr]
    rw [← hs.2.1]
    by_cases fixed : s.2.1 = x.2
    · exact ⟨r, by rw [fixed, mul_assoc], hprime⟩
    refine ⟨s.1^(x.2 - s.2.1) * r, ?_, Or.inr ?_⟩
    · rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hs.2.2.1]
    · have dv : s.1 ∣ s.1^(x.2 - s.2.1) * r := by
        have hle := hs.2.2.1
        have hpow := Nat.pow_dvd_pow s.1 (show 1 ≤ x.2 - s.2.1 by omega)
        rw [pow_one] at hpow
        exact dvd_mul_of_dvd_left hpow _
      rcases hc s (by simp) with he | h17 | h23 | h179
      · exact False.elim (fixed (hs.2.2.2 he))
      · exact Or.inl (by rwa [← h17])
      · exact Or.inr (Or.inl (by rwa [← h23]))
      · exact Or.inr (Or.inr (by rwa [← h179]))

theorem extract (xs ys : List (ℕ × ℕ))
    (h : List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        ([(3,1,true),(7,1,true),(11,1,true),(13,2,true),
          (17,1,false),(23,1,false),(179,1,false)] :
          List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 181) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 181 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 2732300571*x*y ∣ n ∧
      (n ≠ 2732300571*x*y → 2732300571*17 ∣ n ∨ 2732300571*23 ∣ n ∨
        2732300571*179*x*y ∣ n ∨ 2732300571*x*y*x ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  obtain ⟨r, base, extra⟩ : ∃ r : ℕ, (xs.map fun (p,e) => p ^ e).prod = 2732300571 * r ∧
      (r = 1 ∨ 17 ∣ r ∨ 23 ∣ r ∨ 179 ∣ r) :=
    slotsExtra hx (by decide)
  refine ⟨x.1, y.1, start, by omega, px, py, ?_⟩
  rw [List.map_append, List.prod_append, base]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have expand : 2732300571 * r * (x.1^x.2 * y.1^y.2) =
      2732300571*x.1*y.1 * (r * (x.1^(x.2-1) * y.1^(y.2-1))) := by
    rw [mul_assoc 2732300571 x.1 y.1, Nat.mul_mul_mul_comm 2732300571 (x.1 * y.1),
      Nat.mul_mul_mul_comm x.1 y.1, ← pow_succ', ← pow_succ',
      Nat.sub_add_cancel ex, Nat.sub_add_cancel ey]
  refine ⟨⟨_, expand⟩, ?_⟩
  intro ne
  rcases extra with rfl | h17 | h23 | h179
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [expand, one_mul] at ne ⊢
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

  · exact Or.inl (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl _) h17) _)
  · exact Or.inr (Or.inl (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl _) h23) _))
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [mul_assoc (2732300571*179)]
    apply Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) h179)
    simpa only [pow_one] using Nat.mul_dvd_mul
      (Nat.pow_dvd_pow x.1 (show 1 ≤ x.2 from ex))
      (Nat.pow_dvd_pow y.1 (show 1 ≤ y.2 from ey))

end W179

namespace W179

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaMul {a b u v : ℕ} (ha : sigma 1 a = u) (hb : sigma 1 b = v)
    (cop : Nat.Coprime a b) : sigma 1 (a*b) = u*v := by
  rw [isMultiplicative_sigma.map_mul_of_coprime cop, ha, hb]

private theorem abundantOfSigma {n s : ℕ} (hs : sigma 1 n = s) (high : 2*n < s) :
    ¬ n.Deficient := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient
  omega

private theorem sigmaCore : sigma 1 (3*7*11*13^2) = 70272 := by
  have h13 : sigma 1 (13^2) = 183 := by
    rw [sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 13)]
    decide +kernel
  exact sigmaMul (sigmaMul (sigmaMul (sigmaPrime (by decide : Nat.Prime 3))
    (sigmaPrime (by decide : Nat.Prime 7)) (by decide))
    (sigmaPrime (by decide : Nat.Prime 11)) (by decide)) h13 (by decide)

theorem sigmaBase : sigma 1 2732300571 = 5464350720 := by
  have h17 := sigmaPrime (by decide : Nat.Prime 17)
  have h23 := sigmaPrime (by decide : Nat.Prime 23)
  have h179 := sigmaPrime (by norm_num : Nat.Prime 179)
  have h := sigmaMul (sigmaMul (sigmaMul sigmaCore h17 (by decide))
    h23 (by decide)) h179 (by decide)
  norm_num at h
  exact h

theorem sigma17 : sigma 1 46449109707 = 93197537280 := by
  have h17 : sigma 1 (17^2) = 307 := by
    rw [sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 17)]
    decide +kernel
  have h23 := sigmaPrime (by decide : Nat.Prime 23)
  have h179 := sigmaPrime (by norm_num : Nat.Prime 179)
  have h := sigmaMul (sigmaMul (sigmaMul sigmaCore h17 (by decide))
    h23 (by decide)) h179 (by decide)
  norm_num at h
  exact h

theorem no17 : ¬ (2732300571*17).Deficient := by
  rw [show (2732300571*17 : ℕ) = 46449109707 by decide]
  exact abundantOfSigma sigma17 (by decide)

theorem sigma23 : sigma 1 62842913133 = 125907747840 := by
  have h17 := sigmaPrime (by decide : Nat.Prime 17)
  have h23 : sigma 1 (23^2) = 553 := by
    rw [sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 23)]
    decide +kernel
  have h179 := sigmaPrime (by norm_num : Nat.Prime 179)
  have h := sigmaMul (sigmaMul (sigmaMul sigmaCore h17 (by decide))
    h23 (by decide)) h179 (by decide)
  norm_num at h
  exact h

theorem no23 : ¬ (2732300571*23).Deficient := by
  rw [show (2732300571*23 : ℕ) = 62842913133 by decide]
  exact abundantOfSigma sigma23 (by decide)

theorem sigma179 : sigma 1 489081802209 = 978149136384 := by
  have h17 := sigmaPrime (by decide : Nat.Prime 17)
  have h23 := sigmaPrime (by decide : Nat.Prime 23)
  have h179 : sigma 1 (179^2) = 32221 := by
    rw [sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 179)]
    decide +kernel
  have h := sigmaMul (sigmaMul (sigmaMul sigmaCore h17 (by decide))
    h23 (by decide)) h179 (by decide)
  norm_num at h
  exact h

private theorem coprimeBase {p : ℕ} (hp : 181 ≤ p) (pp : p.Prime) :
    Nat.Coprime 2732300571 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 179) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (2732300571 : ℕ) = 3*7*11*13^2*17*23*179 by decide]
  exact ((((((aux 3 (by decide) (by decide)).mul_left
    (aux 7 (by decide) (by decide))).mul_left (aux 11 (by decide) (by decide))).mul_left
    ((aux 13 (by decide) (by decide)).pow_left 2)).mul_left
    (aux 17 (by decide) (by decide))).mul_left
    (aux 23 (by decide) (by decide))).mul_left (aux 179 (by decide) (by decide))

theorem lower {x : ℕ} (hx : 181 ≤ x) (px : x.Prime) (hd : (2732300571*x).Deficient) :
    21821 ≤ x := by
  have hs := sigmaMul sigmaBase (sigmaPrime px) (coprimeBase hx px)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  omega

theorem lower179 {x : ℕ} (hx : 181 ≤ x) (px : x.Prime)
    (hd : (2732300571*179*x).Deficient) : 67608 ≤ x := by
  have cp := (coprimeBase hx px).mul_left
    (Nat.coprime_of_lt_prime (by decide : (179 : ℕ) ≠ 0) (by omega) px).symm
  norm_num at cp hd
  have hs := sigmaMul sigma179 (sigmaPrime px) cp
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  omega

theorem sigmaAll {x y : ℕ} (hx : 181 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (2732300571*x*y) = 5464350720*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 181 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact sigmaMul (sigmaMul sigmaBase (sigmaPrime px) (coprimeBase hx px)) (sigmaPrime py) cy

end W179

namespace W179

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

-- If the excess is 6 then (41737*x - 910725120) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  829458255133306103 % (41737*x - 910725120) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 148 (fun i => scan 148 (fun j => admissible (21821 + (148*i+j)))) = true := by
  decide +kernel

private theorem excludeSix {x y : ℕ} (hx : 21821 ≤ x) (hy : x < y)
    (hu : x < 43642)
    (eq : 5464350720*(x+1)*(y+1) = 2*(2732300571*x*y)+6) : False := by
  let a := 41737*x - 910725120
  let b := 41737*y - 910725120
  have lo : 910725120 ≤ 41737*x :=
    le_trans (by decide : 910725120 ≤ 41737*21821) (Nat.mul_le_mul_left _ hx)
  have ha : a + 910725120 = 41737*x := Nat.sub_add_cancel lo
  have hb : b + 910725120 = 41737*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 829458255133306103 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-21821)/148 < 148 by omega))
    (show (x-21821)%148 < 148 by omega)
  rw [show 21821 + (148*((x-21821)/148)+(x-21821)%148) = x by omega] at test
  have bad : 829458255133306103 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (829458255133306103 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 21821 ≤ x) (hxy : x < y) (py : y.Prime) (_h : 2732300571*x*y < 10^21)
    (ep : 0<E) (he : 5464350720*(x+1)*(y+1)=2*(2732300571*x*y)+E) :
    10 ≤ E ∧ E+10 ≤ 2732050149*(1+x+y) := by
  constructor
  · have hu : x < 43642 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := by omega
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have six : E = 6 := by
      have left : 6 ∣ 5464350720*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 6 ∣ 5464350720) _) _
      rw [he] at left
      have right : 6 ∣ 2*(2732300571*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 6 ∣ 2*2732300571) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he left right
      omega
    exact excludeSix hx (by omega) hu (six ▸ he)
  · have hy' : 21824 ≤ y := by
      by_contra! small
      have casesY : y = 21822 ∨ y = 21823 := by omega
      rcases casesY with rfl | rfl
      · have := (Nat.dvd_prime py).mp (by decide : 2 ∣ 21822)
        omega
      · have := (Nat.dvd_prime py).mp (by decide : 139 ∣ 21823)
        omega
    have large := Nat.mul_le_mul_right (y-21824) hx
    have bound : 21821*y + x*21824 ≤ x*y + 21821*21824 := by
      have expand := congrArg (x * ·) (Nat.sub_add_cancel hy')
      have expand' := congrArg (21821 * ·) (Nat.sub_add_cancel hy')
      nlinarith only [large, expand, expand']
    nlinarith only [bound, he, hx, hy']

end W179
namespace W179

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 11*x+20 ≤ M)
    (hl : 10≤e) (hh : e+10≤M+x*2732050149) :
    ∃ a b : ℕ, (10 ≤ a ∧ a+10 ≤ M) ∧
    (b=0 ∨ (10≤b ∧ b+10≤2732050149) ∨ b=2732050149) ∧ e=a+x*b := by
  by_cases h : e+10≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*2732050149+10 ≤ e
  · exact ⟨e-x*2732050149,2732050149,by omega,by omega,by omega⟩
  let b := min ((e-10)/x) 2732050139
  have lo : 10 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 2732050139 := min_le_right _ _
  have le : x*b ≤ e-10 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+10*x+10 := by
    rcases min_choice ((e-10)/x) 2732050139 with h1|h1
    · have he := Nat.mod_add_div (e-10) x
      have hmod := Nat.mod_lt (e-10) hx
      unfold b
      rw [h1]
      omega
    · unfold b
      rw [h1]
      omega
  exact ⟨e-x*b,b,by omega,by omega,by omega⟩

theorem digits {x y e : ℕ} (hx : 0<x) (hxy : x<y) (hy : y ≤ 17000000)
    (hl : 10≤e) (hh : e+10≤2732050149*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (10≤a ∧ a+10≤2732050149) ∨ a=2732050149) ∧
      (b=0 ∨ (10≤b ∧ b+10≤2732050149) ∨ b=2732050149) ∧
      (c=0 ∨ (10≤c ∧ c+10≤2732050149) ∨ c=2732050149) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=2732050149+x*2732050149) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=2732050149) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W179

namespace W179

private theorem baseCoprimeTail {p : ℕ} (hp : 181 ≤ p) (pp : p.Prime) :
    Nat.Coprime 2732300571 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 179) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (2732300571 : ℕ) = 3*7*11*13*13*17*23*179 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 181 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 2732300571 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 2732300571 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 2732300571 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (2732300571*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (2732300571 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 181 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W179

namespace W179

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 2732300571 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 2732300571 % d = 0) (hs : d < 2732300571) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 2732300571 % d = 0) && validSeed (d-1) ds

private theorem seedSound {lim : ℕ} {ds : List ℕ} (hl : lim ≤ 23)
    (h : validSeed lim ds = true) : reachable lim ds.sum := by
  induction ds generalizing lim with
  | nil => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | cons d ds ih =>
    simp only [validSeed, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨pos, le, dvd⟩, rest⟩ := h
    obtain ⟨s, sup, bound, eq⟩ :=
      addDivisor (ih (show d-1 ≤ 23 by omega) rest) (show d-1 < d by omega) dvd (by omega)
    exact ⟨s, sup, fun i hi => (bound i hi).trans le, by rw [List.sum_cons, eq]⟩

private def seeds : List (List ℕ) := [
  [], [1], [], [3],
  [3, 1], [], [], [7],
  [7, 1], [], [7, 3], [11],
  [11, 1], [13], [13, 1], [11, 3, 1],
  [13, 3], [17], [17, 1], [11, 7, 1],
  [17, 3], [21], [21, 1], [23],
  [23, 1], [21, 3, 1], [23, 3], [23, 3, 1],
  [21, 7], [21, 7, 1], [23, 7], [23, 7, 1],
  [21, 11], [23, 7, 3], [23, 11], [23, 11, 1],
  [23, 13], [23, 13, 1], [23, 11, 3, 1], [23, 13, 3],
  [23, 17], [23, 17, 1], [23, 11, 7, 1], [23, 17, 3],
  [23, 21], [23, 21, 1], [23, 13, 7, 3], [23, 21, 3],
  [23, 21, 3, 1], [21, 17, 11], [23, 17, 7, 3], [23, 21, 7],
  [23, 21, 7, 1], [23, 17, 13], [23, 21, 7, 3], [23, 21, 11],
  [23, 21, 11, 1], [23, 21, 13], [23, 21, 13, 1], [23, 21, 11, 3, 1],
  [23, 21, 13, 3], [23, 21, 17], [23, 21, 17, 1], [23, 21, 11, 7, 1],
  [23, 21, 17, 3], [23, 21, 17, 3, 1], [23, 21, 11, 7, 3, 1], [23, 21, 13, 7, 3],
  [23, 21, 17, 7], [23, 21, 17, 7, 1], [21, 17, 13, 11, 7, 1], [23, 21, 17, 7, 3],
  [23, 21, 17, 11], [23, 21, 17, 11, 1], [23, 21, 17, 13], [23, 21, 17, 13, 1],
  [23, 21, 17, 11, 3, 1], [23, 21, 17, 13, 3], [23, 21, 17, 13, 3, 1], [23, 21, 17, 11, 7],
  [23, 21, 17, 11, 7, 1], [23, 21, 17, 13, 7], [23, 21, 17, 13, 7, 1], [23, 21, 17, 11, 7, 3, 1],
  [23, 21, 17, 13, 7, 3], [23, 21, 17, 13, 11], [23, 21, 17, 13, 11, 1], [],
  [23, 21, 17, 13, 11, 3], [23, 21, 17, 13, 11, 3, 1], [], [],
  [23, 21, 17, 13, 11, 7], [23, 21, 17, 13, 11, 7, 1], [], [23, 21, 17, 13, 11, 7, 3],
  [23, 21, 17, 13, 11, 7, 3, 1]]

private def inWindow (t e : ℕ) : Prop :=
  e = 0 ∨ (10 ≤ e ∧ e+10 ≤ t) ∨ e = t

private def covered (lim t : ℕ) : Prop :=
  ∀ e, inWindow t e → reachable lim e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem initialCover : covered 23 96 := by
  have check : ∀ i : Fin 97, (i.val = 0 ∨ (10 ≤ i.val ∧ i.val+10 ≤ 96) ∨ i.val = 96) →
      let ds := seeds[i.val]?.getD []
      validSeed 23 ds = true ∧ ds.sum = i.val := by decide +kernel
  intro e he
  unfold inWindow at he
  obtain ⟨h, eq⟩ := check ⟨e, by omega⟩ he
  have cert := seedSound (by decide : 23 ≤ 23) h
  rw [eq] at cert
  exact cert

private def grow (lo t : ℕ) : List ℕ → Bool
  | [] => decide (t = 2732050149)
  | d :: ds => decide (lo < d ∧ d < 2732300571 ∧ 2732300571 % d = 0 ∧ d+19 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 2732050149 := by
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
    by_cases low : e+10 ≤ t
    · obtain ⟨s, sup, bound, eq⟩ := h e (by unfold inWindow; omega)
      exact ⟨s, sup, fun i hi => (bound i hi).trans lt.le, eq⟩
    · have sub := h (e-d) (by unfold inWindow; omega)
      have ext := addDivisor sub lt dvd small
      rwa [Nat.add_sub_of_le (show d ≤ e by omega)] at ext

private def tailDivisors : List ℕ := [
  33, 39, 51, 69, 77, 91, 119, 143, 161,
  169, 179, 187, 221, 231, 253, 273, 299, 357,
  391, 429, 483, 507, 537, 561, 663, 759, 897,
  1001, 1173, 1183, 1253, 1309, 1547, 1771, 1859, 1969,
  2093, 2327, 2431, 2737, 2873, 3003, 3043, 3289, 3549,
  3759, 3887, 3927, 4117, 4301, 4641, 5083, 5313, 5577,
  5907, 6279, 6981, 7293, 8211, 8619, 9129, 9867, 11661,
  12351, 12903, 13013, 13783, 15249, 16289, 17017, 20111, 21301,
  23023, 25597, 27209, 28819, 30107, 30251, 31603, 33473, 35581,
  39039, 39559, 41349, 42757, 45287, 48867, 51051, 53521, 55913,
  60333, 63903, 66079, 69069, 69989, 76791, 81627, 86457, 90321,
  90753, 94809, 100419, 106743, 118677, 128271, 135861, 160563, 167739,
  179179, 198237, 209967, 211757, 221221, 234311, 276913, 299299, 317009,
  332761, 374647, 391391, 435149, 462553, 489923, 514267, 537537, 588731,
  635271, 663663, 695773, 702933, 726869, 769879, 830739, 897897, 909857,
  951027, 998283, 1123941, 1174173, 1305447, 1387659, 1469769, 1542801, 1766193,
  2087319, 2180607, 2309637, 2329327, 2729571, 3046043, 3599869, 4121117, 4870411,
  5088083, 5389153, 5656937, 6368999, 6987981, 7653503, 9138129, 10008427, 10799607,
  11828141, 12363351, 14611233, 15264249, 16167459, 16970811, 19106997, 22960509, 30025281,
  35484423, 39598559, 53574521, 70058989, 82796987, 118795677, 130109551, 160723563, 210176967,
  248390961, 390328653, 910766857]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (10≤e ∧ e+10≤2732050149) ∨ e=2732050149) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 2732300571 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 23 96 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W179

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro xs ys h _ n hn hw hdef
  obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W179.extract xs ys h
  have le : 2732300571*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
  have lt : 2732300571*x < n := by
    have hp : 0 < 2732300571*x := Nat.mul_pos (by decide) px.pos
    apply lt_of_lt_of_le _ le
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
  have lo := W179.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
  have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 2732300571 lo)
  have top := le.trans_lt hn
  have hy : y ≤ 17000000 := by omega
  have eq : n=2732300571*x*y := by
    by_contra ne
    rcases big ne with hd | hd | hd | huge
    · exact W179.no17 (hdef _ (Nat.mem_properDivisors.mpr ⟨hd,by omega⟩))
    · exact W179.no23 (hdef _ (Nat.mem_properDivisors.mpr ⟨hd,by omega⟩))
    · have le' : 2732300571*179*x*y ≤ n := Nat.le_of_dvd hw.1.pos hd
      have lt' : 2732300571*179*x < n := by
        apply lt_of_lt_of_le _ le'
        simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<y by omega) (Nat.mul_pos (by decide : 0<2732300571*179) px.pos)
      have xl := W179.lower179 hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans hd,lt'⟩))
      have lower' := Nat.mul_le_mul (Nat.mul_le_mul_left (2732300571*179) xl) (xl.trans hxy.le)
      omega
    · change 2732300571*x*y*x ≤ n at huge
      have minprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2732300571 lo) (lo.trans hxy.le)) lo
      omega
  rw [eq] at hw
  let N := 2732300571*x*y
  let E := (∑ d ∈ N.properDivisors, d) - N
  have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  have ss := W179.sigmaAll hx hxy px py
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
  have he : 5464350720*(x+1)*(y+1) = 2*N+E := by
    rw [← ss]
    change (∑ d ∈ N.properDivisors, d)+N = _
    unfold E
    omega
  obtain ⟨l,u⟩ := W179.excess lo hxy py top ep he
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := W179.digits px.pos hxy hy l u
  obtain ⟨s,sub,sum⟩ := W179.combine hx hxy px py (W179.baseCover a ha)
    (W179.baseCover b hb) (W179.baseCover c hc)
  rw [← e] at sum
  apply hw.2
  refine ⟨hw.1.pos, N.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have tot := Finset.sum_sdiff (f := fun d : ℕ => d) sub
  rw [sum] at tot
  change (∑ d ∈ N.properDivisors \ s, d) = N
  change (∑ d ∈ N.properDivisors \ s, d) + E = ∑ d ∈ N.properDivisors, d at tot
  unfold E at tot
  omega
