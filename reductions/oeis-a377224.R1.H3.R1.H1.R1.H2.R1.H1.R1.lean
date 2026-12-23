import OMAReductions.R_oeis_a377224_R1_H3_R1_H1_R1_H2_R1

-- Credit: @lettucrisp (Codex, gpt-6.2-sol).
-- Reuse the parent's integral rotation criterion at denominator 3 * 41.
-- The parent imports the three-square theorem with its original attribution.

namespace OMA.R_oeis_a377224_R1_H3_R1_H1_R1_H2_R1_H1_R1

open OMA.R_oeis_a377224_R1 (mod5_cases_of_sum_three_sq align_mod5_two rotate_div3)

private abbrev Vec := ℤ × ℤ × ℤ
private abbrev Mat := Vec × Vec × Vec

private abbrev dot (r : Vec) (x y z : ℤ) : ℤ :=
  r.1 * x + r.2.1 * y + r.2.2 * z

private abbrev gram (d : ℤ) (a : Mat) : Prop :=
  let r := a.1
  let s := a.2.1
  let t := a.2.2
  r.1^2 + s.1^2 + t.1^2 = d^2 ∧
  r.2.1^2 + s.2.1^2 + t.2.1^2 = d^2 ∧
  r.2.2^2 + s.2.2^2 + t.2.2^2 = d^2 ∧
  r.1 * r.2.1 + s.1 * s.2.1 + t.1 * t.2.1 = 0 ∧
  r.1 * r.2.2 + s.1 * s.2.2 + t.1 * t.2.2 = 0 ∧
  r.2.1 * r.2.2 + s.2.1 * s.2.2 + t.2.1 * t.2.2 = 0

private abbrev valid (d : ℤ) (a : Mat) : Prop :=
  gram d a ∧ 3 ∣ dot a.1 1 1 1 ∧ 3 ∣ dot a.2.1 1 1 1 ∧
    3 ∣ dot a.2.2 1 1 1 ∧ 5 ∣ dot a.1 1 1 1

private abbrev hit (p : ℤ) (a : Mat) (x y z : ℤ) : Prop :=
  p ∣ dot a.1 x y z ∧ p ∣ dot a.2.1 x y z ∧ p ∣ dot a.2.2 x y z

private theorem gram_norm {d : ℤ} {a : Mat} (h : gram d a) (x y z : ℤ) :
    dot a.1 x y z ^ 2 + dot a.2.1 x y z ^ 2 + dot a.2.2 x y z ^ 2 =
      d^2 * (x^2 + y^2 + z^2) := by
  rcases h with ⟨hx, hy, hz, hxy, hxz, hyz⟩
  dsimp only [dot]
  linear_combination x^2 * hx + y^2 * hy + z^2 * hz +
    (2*x*y) * hxy + (2*x*z) * hxz + (2*y*z) * hyz

private theorem dot_mod (r : Vec) {q x y z x' y' z' : ℤ}
    (hx : x ≡ x' [ZMOD q]) (hy : y ≡ y' [ZMOD q]) (hz : z ≡ z' [ZMOD q]) :
    dot r x y z ≡ dot r x' y' z' [ZMOD q] := by
  exact ((hx.mul_left r.1).add (hy.mul_left r.2.1)).add (hz.mul_left r.2.2)

private theorem dot_dvd_of_eq_mod (r : Vec) {q x y z w : ℤ}
    (hx : x ≡ w [ZMOD q]) (hy : y ≡ w [ZMOD q]) (hz : z ≡ w [ZMOD q])
    (h : q ∣ dot r 1 1 1) : q ∣ dot r x y z := by
  have hd := dot_mod r hx hy hz
  have e : dot r w w w = dot r 1 1 1 * w := by dsimp only [dot]; ring
  rw [e] at hd
  exact Int.dvd_of_emod_eq_zero (hd.eq.trans (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left h w)))

private theorem divisible_lift (r : Vec) {p x y z : ℤ}
    (h : p ∣ dot r (x % p) (y % p) (z % p)) : p ∣ dot r x y z := by
  have hd := dot_mod r (Int.mod_modEq x p).symm (Int.mod_modEq y p).symm
    (Int.mod_modEq z p).symm
  exact Int.dvd_of_emod_eq_zero (hd.eq.trans (Int.emod_eq_zero_of_dvd h))

private theorem apply_matrix {p x y z : ℤ} {a : Mat}
    (hp : 0 < p) (hp3 : IsCoprime (3 : ℤ) p) (hp5 : IsCoprime (5 : ℤ) (3*p))
    (hvalid : valid (3*p) a) (hhit : hit p a x y z)
    (hx : x % 5 = 2) (hy : y % 5 = 2) (hz : z % 5 = 2)
    (hxy : x % 3 = y % 3) (hxz : x % 3 = z % 3) :
    ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨hg, hr, hs, ht, hr5⟩ := hvalid
  let r := dot a.1 x y z
  let s := dot a.2.1 x y z
  let t := dot a.2.2 x y z
  have join3 (w : ℤ) (h1 : 3 ∣ w) (h2 : p ∣ w) : (3*p) ∣ w := by
    exact hp3.mul_dvd h1 h2
  have h3 (u : Vec) (hu : 3 ∣ dot u 1 1 1) : 3 ∣ dot u x y z :=
    dot_dvd_of_eq_mod u Int.ModEq.rfl (show y ≡ x [ZMOD 3] from hxy.symm)
      (show z ≡ x [ZMOD 3] from hxz.symm) hu
  obtain ⟨R,hR⟩ := join3 r (h3 _ hr) hhit.1
  obtain ⟨S,hS⟩ := join3 s (h3 _ hs) hhit.2.1
  obtain ⟨T,hT⟩ := join3 t (h3 _ ht) hhit.2.2
  have h5 : 5 ∣ r := dot_dvd_of_eq_mod a.1 (show x ≡ 2 [ZMOD 5] from hx)
    (show y ≡ 2 [ZMOD 5] from hy) (show z ≡ 2 [ZMOD 5] from hz) hr5
  have hR5 : 5 ∣ R := by
    rw [hR] at h5
    exact hp5.dvd_of_dvd_mul_left h5
  obtain ⟨k,hk⟩ := hR5
  have e : r^2+s^2+t^2 = (3*p)^2 * (x^2+y^2+z^2) := gram_norm hg x y z
  rw [hR,hS,hT,hk] at e
  refine ⟨k,S,T,?_⟩
  apply mul_left_cancel₀ (show (3*p)^2 ≠ 0 by positivity)
  linear_combination e

private abbrev residues (p : ℕ) (r : ℤ) : Prop :=
  p = 41 ∧ r ∈ ([0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40] : List ℤ)

private abbrev table41 (i : Fin 42) : Mat :=
  ([
    ((-117, -12, -36), (-12, -99, 72), (36, -72, -93)),
    ((-117, -36, -12), (-12, 72, -99), (36, -93, -72)),
    ((-12, -117, -36), (-99, -12, 72), (-72, 36, -93)),
    ((-12, -36, -117), (-99, 72, -12), (-72, -93, 36)),
    ((-36, -117, -12), (72, -12, -99), (-93, 36, -72)),
    ((-36, -12, -117), (72, -99, -12), (-93, -72, 36)),
    ((36, 72, -93), (-117, 12, -36), (-12, 99, 72)),
    ((36, -93, 72), (-117, -36, 12), (-12, 72, 99)),
    ((72, 36, -93), (12, -117, -36), (99, -12, 72)),
    ((72, -93, 36), (12, -36, -117), (99, 72, -12)),
    ((-93, 36, 72), (-36, -117, 12), (72, -12, 99)),
    ((-93, 72, 36), (-36, 12, -117), (72, 99, -12)),
    ((-12, 99, -72), (-117, 12, 36), (36, 72, 93)),
    ((-12, -72, 99), (-117, 36, 12), (36, 93, 72)),
    ((99, -12, -72), (12, -117, 36), (72, 36, 93)),
    ((99, -72, -12), (12, 36, -117), (72, 93, 36)),
    ((-72, -12, 99), (36, -117, 12), (93, 36, 72)),
    ((-72, 99, -12), (36, 12, -117), (93, 72, 36)),
    ((-72, -27, -96), (-69, -72, 72), (72, -96, -27)),
    ((-72, -96, -27), (-69, 72, -72), (72, -27, -96)),
    ((-27, -72, -96), (-72, -69, 72), (-96, 72, -27)),
    ((-27, -96, -72), (-72, 72, -69), (-96, -27, 72)),
    ((-96, -72, -27), (72, -69, -72), (-27, 72, -96)),
    ((-96, -27, -72), (72, -72, -69), (-27, -96, 72)),
    ((-69, 72, 72), (-72, 27, -96), (72, 96, -27)),
    ((72, -69, 72), (27, -72, -96), (96, 72, -27)),
    ((72, 72, -69), (27, -96, -72), (96, -27, 72)),
    ((22, 22, -119), (-121, 2, -22), (-2, 121, 22)),
    ((22, -119, 22), (-121, -22, 2), (-2, 22, 121)),
    ((-119, 22, 22), (-22, -121, 2), (22, -2, 121)),
    ((-89, 22, 82), (-58, 71, -82), (62, 98, 41)),
    ((-89, 82, 22), (-58, -82, 71), (62, 41, 98)),
    ((22, -89, 82), (71, -58, -82), (98, 62, 41)),
    ((22, 82, -89), (71, -82, -58), (98, 41, 62)),
    ((82, -89, 22), (-82, -58, 71), (41, 62, 98)),
    ((82, 22, -89), (-82, 71, -58), (41, 98, 62)),
    ((-98, 7, -74), (-73, 14, 98), (14, 122, -7)),
    ((-98, -74, 7), (-73, 98, 14), (14, -7, 122)),
    ((7, -98, -74), (14, -73, 98), (122, 14, -7)),
    ((7, -74, -98), (14, 98, -73), (122, -7, 14)),
    ((-74, -98, 7), (98, -73, 14), (-7, 14, 122)),
    ((-74, 7, -98), (98, 14, -73), (-7, 122, 14))
  ] : List Mat).getD i.val ((0,0,0),(0,0,0),(0,0,0))

private theorem valid41 : ∀ i, valid 123 (table41 i) := by decide +kernel

private def reduce41 (x : ℤ) : Fin 41 := ⟨(x % 41).toNat, by
  have h₁ := Int.emod_nonneg x (by decide : (41 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 41)
  omega⟩

private theorem reduce41_val (x : ℤ) : ((reduce41 x).val : ℤ) = x % 41 :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))

private theorem normalized1 : ∀ b c : Fin 41,
    residues 41 ((1 + (b.val : ℤ)^2 + (c.val : ℤ)^2) % 41) →
    ∃ i, hit 41 (table41 i) 1 b.val c.val := by
  intro b
  fin_cases b <;> decide +kernel

private theorem normalized2 : ∀ c : Fin 41,
    residues 41 ((1 + (c.val : ℤ)^2) % 41) →
    ∃ i, hit 41 (table41 i) 0 1 c.val := by
  decide +kernel

private theorem normalized3 : residues 41 1 → ∃ i, hit 41 (table41 i) 0 0 1 := by
  decide +kernel

private theorem res_mul_sq : ∀ s t : Fin 41, residues 41 s.val →
    residues 41 (((s.val : ℤ) * (t.val : ℤ)^2) % 41) := by
  intro s
  fin_cases s <;> decide +kernel

private theorem inv41 : ∀ a : Fin 41, a.val ≠ 0 →
    ∃ t : Fin 41, t.val ≠ 0 ∧ (a.val : ℤ) * t.val ≡ 1 [ZMOD 41] := by
  intro a
  fin_cases a <;> decide +kernel

private theorem scaled41 {a b c a' b' c' t : Fin 41}
    (ht : t.val ≠ 0)
    (ha : (a.val : ℤ) * t.val ≡ a'.val [ZMOD 41])
    (hb : (b.val : ℤ) * t.val ≡ b'.val [ZMOD 41])
    (hc : (c.val : ℤ) * t.val ≡ c'.val [ZMOD 41])
    (h : residues 41 (((a.val : ℤ)^2+(b.val : ℤ)^2+(c.val : ℤ)^2) % 41))
    (normCover : residues 41 (((a'.val : ℤ)^2+(b'.val : ℤ)^2+(c'.val : ℤ)^2) % 41) →
      ∃ i, hit 41 (table41 i) a'.val b'.val c'.val) :
    ∃ i, hit 41 (table41 i) a.val b.val c.val := by
  let norm := (a.val : ℤ)^2 + (b.val : ℤ)^2 + (c.val : ℤ)^2
  let rem := reduce41 norm
  have hrem : (rem.val : ℤ) = norm % 41 := reduce41_val norm
  have hnorm := ((ha.pow 2).add (hb.pow 2)).add (hc.pow 2)
  have he : ((a.val : ℤ)*t.val)^2 + ((b.val : ℤ)*t.val)^2 +
      ((c.val : ℤ)*t.val)^2 = norm * (t.val : ℤ)^2 := by
    dsimp [norm]
    ring
  rw [he] at hnorm
  have hscale : (rem.val : ℤ) * (t.val : ℤ)^2 ≡ norm * (t.val : ℤ)^2 [ZMOD 41] := by
    rw [hrem]
    exact (Int.mod_modEq norm 41).mul_right _
  obtain ⟨i, hi⟩ := normCover (by
    rw [← (hscale.trans hnorm).eq]
    exact res_mul_sq rem t (hrem.symm ▸ h))
  have unscale (r : Vec) (hd : 41 ∣ dot r a'.val b'.val c'.val) :
      41 ∣ dot r a.val b.val c.val := by
    have hdot := dot_mod r ha hb hc
    have hfac : dot r ((a.val : ℤ)*t.val) ((b.val : ℤ)*t.val) ((c.val : ℤ)*t.val) =
        dot r a.val b.val c.val * t.val := by
      dsimp only [dot]
      ring
    rw [hfac] at hdot
    have hp : Prime (41 : ℤ) := by norm_num
    have hdvd := Int.dvd_of_emod_eq_zero (hdot.eq.trans (Int.emod_eq_zero_of_dvd hd))
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact h
    · have hz := Int.emod_eq_zero_of_dvd h
      have htlt : (t.val : ℤ) < 41 := by exact_mod_cast t.isLt
      have htpos : 0 < (t.val : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ht
      omega
  exact ⟨i, unscale _ hi.1, unscale _ hi.2.1, unscale _ hi.2.2⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cover41 : ∀ a b c : Fin 41,
    residues 41 (((a.val : ℤ)^2+(b.val : ℤ)^2+(c.val : ℤ)^2) % 41) →
    ∃ i, hit 41 (table41 i) a.val b.val c.val := by
  intro a b c h
  have reduce_mod (x : ℤ) : x ≡ (reduce41 x).val [ZMOD 41] := by
    rw [reduce41_val x]
    exact (Int.mod_modEq x 41).symm
  by_cases ha : a.val = 0
  · by_cases hb : b.val = 0
    · by_cases hc : c.val = 0
      · exact ⟨0, by simp [hit, dot, ha, hb, hc]⟩
      obtain ⟨t, ht, hct⟩ := inv41 c hc
      have hat : (a.val : ℤ)*t.val ≡ ((0 : Fin 41).val : ℤ) [ZMOD 41] := by
        simp [ha]
      have hbt : (b.val : ℤ)*t.val ≡ ((0 : Fin 41).val : ℤ) [ZMOD 41] := by
        simp [hb]
      exact scaled41 (a' := 0) (b' := 0) (c' := 1) ht hat hbt hct h
        (by simpa using normalized3)
    obtain ⟨t, ht, hbt⟩ := inv41 b hb
    have hat : (a.val : ℤ)*t.val ≡ ((0 : Fin 41).val : ℤ) [ZMOD 41] := by
      simp [ha]
    exact scaled41 (a' := 0) (b' := 1) ht hat hbt (reduce_mod _) h
      (by simpa using normalized2 (reduce41 ((c.val : ℤ)*t.val)))
  obtain ⟨t, ht, hat⟩ := inv41 a ha
  exact scaled41 (a' := 1) ht hat (reduce_mod _) (reduce_mod _) h
    (by simpa using normalized1 (reduce41 ((b.val : ℤ)*t.val)) (reduce41 ((c.val : ℤ)*t.val)))

private theorem lift_matrix {p : ℕ} {m x y z : ℤ} {table : Fin (p+1) → Mat}
    (hp : 0 < p) (hp3 : IsCoprime (3 : ℤ) (p : ℤ))
    (hp5 : IsCoprime (5 : ℤ) (3*(p : ℤ)))
    (cert : ∀ i, valid (3*(p : ℤ)) (table i))
    (cover : ∀ a b c : Fin p,
      residues p (((a.val : ℤ)^2+(b.val : ℤ)^2+(c.val : ℤ)^2) % (p : ℤ)) →
      ∃ i, hit (p : ℤ) (table i) a.val b.val c.val)
    (hgood : residues p (m % (p : ℤ)))
    (hsum : x^2+y^2+z^2=m)
    (hx : x % 5 = 2) (hy : y % 5 = 2) (hz : z % 5 = 2)
    (hxy : x % 3 = y % 3) (hxz : x % 3 = z % 3) :
    ∃ k u v : ℤ, 25*k^2+u^2+v^2 = m := by
  have hpi : (0 : ℤ) < p := by exact_mod_cast hp
  let a : Fin p := ⟨(x % (p : ℤ)).toNat, by
    have := Int.emod_lt_of_pos x hpi
    omega⟩
  let b : Fin p := ⟨(y % (p : ℤ)).toNat, by
    have := Int.emod_lt_of_pos y hpi
    omega⟩
  let c : Fin p := ⟨(z % (p : ℤ)).toNat, by
    have := Int.emod_lt_of_pos z hpi
    omega⟩
  have ha : (a.val : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpi))
  have hb : (b.val : ℤ) = y % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpi))
  have hc : (c.val : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpi))
  have e := (((Int.mod_modEq x (p : ℤ)).pow 2).add ((Int.mod_modEq y (p : ℤ)).pow 2)).add
    ((Int.mod_modEq z (p : ℤ)).pow 2)
  have harg : residues p (((a.val : ℤ)^2+(b.val : ℤ)^2+(c.val : ℤ)^2) % (p : ℤ)) := by
    rw [ha, hb, hc, e.eq, hsum]
    exact hgood
  obtain ⟨i, hi⟩ := cover a b c harg
  rcases hi with ⟨hir, his, hit'⟩
  rw [ha, hb, hc] at hir his hit'
  have hhit : hit (p : ℤ) (table i) x y z :=
    ⟨divisible_lift _ hir, divisible_lift _ his, divisible_lift _ hit'⟩
  rw [← hsum]
  exact apply_matrix hpi hp3 hp5 (cert i) hhit hx hy hz hxy hxz

private theorem align_or_finish (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2)
    (hm : (x^2+y^2+z^2)%3=0) :
    (x % 3 = y % 3 ∧ x % 3 = z % 3) ∨
      ∃ k b c : ℤ, 25*k^2+b^2+c^2=x^2+y^2+z^2 := by
  have congr := (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add
    ((Int.mod_modEq z 3).pow 2)
  have hsum : ((x%3)^2+(y%3)^2+(z%3)^2)%3=0 := congr.eq.trans hm
  have hr : (x%3 = y%3 ∧ x%3 = z%3) ∨ (x+2*y+2*z)%3=0 ∨
      (y+2*z+2*x)%3=0 ∨ (z+2*x+2*y)%3=0 := by
    by_contra! h
    have X : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
    have Y : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
    have Z : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
    rcases X with X|X|X <;> rcases Y with Y|Y|Y <;> rcases Z with Z|Z|Z <;>
      simp [X,Y,Z] at hsum <;> omega
  rcases hr with yes | h | h | h
  · exact Or.inl yes
  · exact Or.inr (rotate_div3 x y z _ rfl hx hy hz h)
  · exact Or.inr (rotate_div3 y z x _ (by ring) hy hz hx h)
  · exact Or.inr (rotate_div3 z x y _ (by ring) hz hx hy h)

private theorem from_three_squares {p : ℕ} {m : ℤ} {table : Fin (p+1) → Mat}
    (hp : 0 < p) (hp3 : IsCoprime (3 : ℤ) (p : ℤ))
    (hp5 : IsCoprime (5 : ℤ) (3*(p : ℤ)))
    (cert : ∀ i, valid (3*(p : ℤ)) (table i))
    (cover : ∀ a b c : Fin p,
      residues p (((a.val : ℤ)^2+(b.val : ℤ)^2+(c.val : ℤ)^2) % (p : ℤ)) →
      ∃ i, hit (p : ℤ) (table i) a.val b.val c.val)
    (hgood : residues p (m % (p : ℤ)))
    (h5 : m % 5 = 2) (h3 : m % 3 = 0) (h : ∃ a b c : ℤ, a^2+b^2+c^2=m) :
    ∃ k u v : ℤ, 25*k^2+u^2+v^2=m := by
  obtain ⟨a,b,c,he⟩ := h
  rcases mod5_cases_of_sum_three_sq a b c (by rwa [he]) with (ha|hb|hc) | ⟨ha,hb,hc⟩
  · obtain ⟨k,rfl⟩ := Int.dvd_of_emod_eq_zero ha
    exact ⟨k,b,c, by linarith only [he]⟩
  · obtain ⟨k,rfl⟩ := Int.dvd_of_emod_eq_zero hb
    exact ⟨k,a,c, by linarith only [he]⟩
  · obtain ⟨k,rfl⟩ := Int.dvd_of_emod_eq_zero hc
    exact ⟨k,a,b, by linarith only [he]⟩
  obtain ⟨x,hx,hx5,_⟩ := align_mod5_two a ha
  obtain ⟨y,hy,hy5,_⟩ := align_mod5_two b hb
  obtain ⟨z,hz,hz5,_⟩ := align_mod5_two c hc
  have hm : x^2+y^2+z^2=m := by rwa [hx,hy,hz]
  rcases align_or_finish x y z hx5 hy5 hz5 (hm.symm ▸ h3) with ⟨hxy,hxz⟩ | solved
  · exact lift_matrix hp hp3 hp5 cert cover hgood hm hx5 hy5 hz5 hxy hxz
  · simpa only [hm] using solved

def H1 : Prop := ∀ n : ℕ, n % 9 = 2 →
  ¬ ((((20*n+2:ℕ):ℤ):ZMod 11) ∈ [0, 2, 6, 7, 8, 10]) →
  ¬ ((20*(n:ℤ)+2) % 17 ∈ ([0, 1, 2, 4, 8, 9, 13, 15, 16] : List ℤ)) →
  ¬ ((20*(n:ℤ)+2) % 23 ∈ ([0, 5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22] : List ℤ)) →
  ¬ ((20*(n:ℤ)+2) % 29 ∈ ([0, 1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28] : List ℤ)) →
  ¬ ((20*(n:ℤ)+2) % 41 ∈ ([0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40] : List ℤ)) →
  n % 2 = 0 →
  Squarefree (20*n+2) →
  ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

def H2 : Prop := ∀ n : ℕ, n % 9 = 2 →
  ¬ ((((20*n+2:ℕ):ℤ):ZMod 11) ∈ [0, 2, 6, 7, 8, 10]) →
  ¬ ((20*(n:ℤ)+2) % 17 ∈ ([0, 1, 2, 4, 8, 9, 13, 15, 16] : List ℤ)) →
  ¬ ((20*(n:ℤ)+2) % 23 ∈ ([0, 5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22] : List ℤ)) →
  ¬ ((20*(n:ℤ)+2) % 29 ∈ ([0, 1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28] : List ℤ)) →
  ¬ ((20*(n:ℤ)+2) % 41 ∈ ([0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40] : List ℤ)) →
  n % 2 = 1 →
  Squarefree (20*n+2) →
  ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

private theorem input_as_three (n : ℕ) : ∃ a b c : ℤ, a^2+b^2+c^2=20*(n:ℤ)+2 := by
  have allowed : ¬ ∃ a b : ℕ, 20*n+2 = 4^a*(8*b+7) := by
    rintro ⟨a,b,e⟩
    cases a with
    | zero => simp at e; omega
    | succ a =>
      have h : 4 ∣ 20*n+2 := ⟨4^a*(8*b+7), by rw [e, pow_succ]; ring⟩
      omega
  obtain ⟨a,b,c,h⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven _ allowed
  exact ⟨a,b,c,by exact_mod_cast h⟩

theorem main : H1 → H2 → OMA.R_oeis_a377224_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro heven hodd n hn h11 h17 h23 h29 hsq
  have hs := input_as_three n
  have h5 : (20*(n:ℤ)+2)%5=2 := by omega
  have hn' : (n:ℤ) % 9 = 2 := by exact_mod_cast hn
  have h3 : (20*(n:ℤ)+2)%3=0 := by omega
  by_cases h41 : (20*(n:ℤ)+2) % 41 ∈ ([0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40] : List ℤ)
  · exact from_three_squares (p := 41) (table := table41) (by decide)
      ⟨14, -1, by norm_num⟩ ⟨-49, 2, by norm_num⟩ valid41 cover41
      (by simp [residues, h41]) h5 h3 hs
  by_cases hn2 : n % 2 = 0
  · exact heven n hn h11 h17 h23 h29 h41 hn2 hsq
  · exact hodd n hn h11 h17 h23 h29 h41 (by omega) hsq

end OMA.R_oeis_a377224_R1_H3_R1_H1_R1_H2_R1_H1_R1
