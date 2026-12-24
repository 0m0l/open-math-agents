import OMAReductions.R_oeis_a335654_R1_H1_R1
import Mathlib

/-!
OEIS A335654, reduction of R1.H1.R1.H1, the branch with no factor 7.
Credit: @Valdemar1703

Write Q(n) for quadElems n, and call m/e the coindex of a length e.
Under the initial segment assumption, if 8 does not divide m and the only
prime divisor 3 mod 4 is 3, then 108 divides m. More precisely, the full
power of 3 dividing m occurs as a diagonal for m/2 (power_diagonal).
For n=m/2 and D=max Q(n), the interval [n/(2D), 3n/(2D)) contains no
divisor of n congruent to 9 mod 12 (Thin.gap_interval).

The common idea is to study both b+a and b-a for a diagonal coindex a and
a leg coindex b. After removing the gcd of the other two coindices, if
either a or b is free of inert primes, so are both the sum and difference.
Their odd parts, and in the equal parity case their exact powers of 2,
then impose restrictions on b. A second ingredient is projection from
2n to n at all lengths twice an odd number. The last two steps concern
only coverage by boxes with odd diagonal. H1 handles the half modulus.

Coindices from @perturbedmuffin (#146706), with work by @lania980 and
@green87945 (#215459). The proof reuses quad_mem from #146706 and
coindex helpers from my #328978, which adapted the extraction of
@Zihanbubu (#326868) and used @vavo's desk work and @NIGHTPURI's
inert-prime obstruction. Neither pending file is a dependency.
An independent Gemini Neon attempt also found the half-modulus projection
and the 108 restriction. All Lean arguments here were checked locally.
-/

namespace OMA.R_oeis_a335654_R1_H1_R1_H1_R1
open OMA.S_oeis_a335654

/-- With one factor of 2 the unresolved case has a second inert prime. At the
top D no odd coindex made entirely of split primes reaches the active range. -/
def H1 : Prop := ∀ n D : ℕ, 0 < n → 6 ∣ n → ¬4 ∣ n → ¬7 ∣ n →
  (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q%4=3 ∧ 11 ≤ q) →
  1 ∈ quadElems n → D ∈ quadElems n → (∀ r ∈ quadElems n, r ≤ D) → 10*D < n →
  (∀ s : ℕ, s ∣ n → s%2=1 → (∀ p : ℕ, p.Prime → p ∣ s → p%4 ≠ 3) → D*s < n) →
  ∃ r : ℕ, r ∣ n ∧ r < D ∧ r ∉ quadElems n

/-- Mixed inert primes, two factors of 2. Show that the boxes with odd
diagonal leave a required length uncovered even after all the boxes from
the half modulus and their doubles have been used. -/
def H2 : Prop := ∀ n D W : ℕ, 0 < n → 6 ∣ n → ¬4 ∣ n → ¬7 ∣ n →
  1 ∈ quadElems (2*n) → W ∈ quadElems (2*n) → (∀ v ∈ quadElems (2*n), v ≤ W) →
  10*W < 2*n → D ∈ quadElems n → (∀ v ∈ quadElems n, v ≤ D) → 2*D ≤ W →
  (∃ r : ℕ, r ∣ n ∧ r < D ∧ r ∉ quadElems n) →
  (∀ u : ℕ, u ∣ n → u%2=1 → 2*u ≤ W → u ∈ quadElems n ∨ 2*u ∈ quadElems n) →
  (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q%4=3 ∧ 11 ≤ q) →
  ∃ r e : ℕ, r ∣ n ∧ r ∉ quadElems n ∧
    ((r%2=1 ∧ e=r) ∨ (2 ∣ r ∧ e=2*r)) ∧ e < W ∧
    ∀ x y z w : ℕ, x ∣ 2*n → y ∣ 2*n → z ∣ 2*n → w ∣ 2*n →
      x < y → y < z → x^2+y^2+z^2=w^2 → w%2=1 →
      ¬(e=x ∨ e=y ∨ e=z ∨ e=w)

/-- The single inert prime case of the same covering problem, now
restricted to the power diagonal and the forbidden divisor interval. -/
def H3 : Prop := ∀ n D W : ℕ, 0 < n → 6 ∣ n → ¬4 ∣ n → ¬7 ∣ n →
  1 ∈ quadElems (2*n) → W ∈ quadElems (2*n) → (∀ v ∈ quadElems (2*n), v ≤ W) →
  10*W < 2*n → D ∈ quadElems n → (∀ v ∈ quadElems n, v ≤ D) → 2*D ≤ W →
  (∃ r : ℕ, r ∣ n ∧ r < D ∧ r ∉ quadElems n) →
  (∀ u : ℕ, u ∣ n → u%2=1 → 2*u ≤ W → u ∈ quadElems n ∨ 2*u ∈ quadElems n) →
  (∀ q : ℕ, q.Prime → q ∣ n → q%4=3 → q=3) → 54 ∣ n →
  (∃ k x y z : ℕ, 3 ≤ k ∧ 3^k ∣ n ∧ ¬3^(k+1) ∣ n ∧ x ∣ n ∧ y ∣ n ∧ z ∣ n ∧
    0 < x ∧ x < y ∧ y < z ∧ z < 3^k ∧ x^2+y^2+z^2=(3^k)^2) →
  (∀ s : ℕ, s ∣ n → s%12=9 → 2*D*s < n ∨ 3*n ≤ 2*D*s) →
  ∃ r e : ℕ, r ∣ n ∧ r ∉ quadElems n ∧
    ((r%2=1 ∧ e=r) ∨ (2 ∣ r ∧ e=2*r)) ∧ e < W ∧
    ∀ x y z w : ℕ, x ∣ 2*n → y ∣ 2*n → z ∣ 2*n → w ∣ 2*n →
      x < y → y < z → x^2+y^2+z^2=w^2 → w%2=1 →
      ¬(e=x ∨ e=y ∨ e=z ∨ e=w)

open OMA.R_oeis_a335654_R1_H1_R1

variable {a b c d p q m L t : ℕ}

lemma Row.flip (e : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) : b^2*d^2*c^2 = a^2 * (b^2*d^2 + b^2*c^2 + d^2*c^2) := by
  convert e using 1 <;> ring

lemma Row.swap (e : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) : c^2*b^2*d^2 = a^2 * (c^2*b^2 + c^2*d^2 + b^2*d^2) := by
  convert e using 1 <;> ring

/-- Cancel the common factor in the last two entries. -/
lemma Row.pair (e : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) (hc : 0 < c) (_hd : 0 < d) :
    ∃ r s z : ℕ, r.Coprime s ∧ 0 < r ∧ c ∣ z ∧ d ∣ z ∧
      b^2*z^2 = a^2*z^2 + (a*b)^2 * (r^2 + s^2) := by
  obtain ⟨r,s,co,hc',hd'⟩ := Nat.exists_coprime c d
  let g := c.gcd d
  have gp : 0 < g := Nat.gcd_pos_of_pos_left d hc
  change c = r*g at hc'
  change d = s*g at hd'
  have rp : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hc'; omega)
  refine ⟨r,s,r*s*g,co,rp,⟨s,?_⟩,⟨r,?_⟩,?_⟩
  · rw [hc']; ring
  · rw [hd']; ring
  apply Nat.eq_of_mul_eq_mul_left (pow_pos gp 2)
  rw [hc',hd'] at e
  convert e using 1 <;> ring

lemma no_inert {r s : ℕ} (co : r.Coprime s) (hr : 0 < r)
    (pq : q.Prime) (hq : q % 4 = 3) : ¬q ∣ r^2 + s^2 := by
  intro h
  exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
    (Nat.mem_primeFactors.mpr ⟨pq,h,by positivity⟩)
    (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl co) hq

lemma one_mod_four (n : ℕ) (odd : n % 2 = 1)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → l % 4 ≠ 3) : n % 4 = 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => decide
  | prime p hp =>
    have := h p hp dvd_rfl
    omega
  | mul x y hx hy =>
    have ox : x % 2 = 1 := by
      by_contra hb
      have := dvd_trans (show 2 ∣ x by omega) (dvd_mul_right x y)
      omega
    have oy : y % 2 = 1 := by
      by_contra hb
      have := dvd_trans (show 2 ∣ y by omega) (dvd_mul_left y x)
      omega
    rw [Nat.mul_mod, hx ox (fun l pl hl => h l pl (hl.trans (dvd_mul_right _ _))),
      hy oy (fun l pl hl => h l pl (hl.trans (dvd_mul_left _ _)))]
    
-- The parity descent and passage to coindices here adapt @Zihanbubu's
-- https://github.com/lefttosolve2/open-math-agents/pull/326868
-- using @green87945's box and @perturbedmuffin's quad_classify.
lemma even_smallest (a w : ℕ) (hw : 0 < w) (x y z : ℕ)
    (hx : x ∣ w*a) (hy : y ∣ w*a) (hz : z ∣ w*a)
    (E : x^2+y^2+z^2=w^2) : 2 ∣ a := by
  induction w using Nat.strong_induction_on generalizing x y z with
  | h w ih =>
    have mod4 := congrArg (fun t : ℕ => t % 4) E
    change (x^2+y^2+z^2)%4 = w^2%4 at mod4
    rw [Nat.add_mod, Nat.add_mod (x^2), sq4, sq4, sq4, sq4] at mod4
    by_cases hw2 : 2 ∣ w
    · obtain ⟨W,rfl⟩ := hw2
      obtain ⟨X,rfl⟩ : 2 ∣ x := by omega
      obtain ⟨Y,rfl⟩ : 2 ∣ y := by omega
      obtain ⟨Z,rfl⟩ : 2 ∣ z := by omega
      rw [mul_assoc] at hx hy hz
      exact ih W (by omega) (by omega) X Y Z
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hx)
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hy)
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hz) (by nlinarith)
    · apply (Nat.prime_two.dvd_mul.mp (show 2 ∣ w*a from ?_)).resolve_left hw2
      have alt : 2 ∣ x ∨ 2 ∣ y ∨ 2 ∣ z := by omega
      rcases alt with h | h | h
      · exact h.trans hx
      · exact h.trans hy
      · exact h.trans hz

-- Adapt the clearing of denominators in R1.quad_classify.
lemma indices {m t e : ℕ} (hm : 0 < m) (me : m = e*t) (he : e ∈ quadElems m) :
    ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ 2 ∣ a ∧
      a ∣ m ∧ b ∣ m ∧ c ∣ m ∧ d ∣ m ∧ b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2) ∧
      (t = a ∨ t = b ∨ t = c ∨ t = d) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hx0,hxy,hyz,hzw,heq,which⟩ := box hm he
  obtain ⟨d,hd⟩ := hx
  obtain ⟨c,hc⟩ := hy
  obtain ⟨b,hb⟩ := hz
  obtain ⟨a,ha⟩ := hw
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at ha; omega)
  have ab : a < b := by nlinarith
  have bc : b < c := by nlinarith
  have cd : c < d := by nlinarith
  have key : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2) := by
    symm
    have hm2 : 0 < m ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hm2
    have e1 : m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) = (a * b * c * d) ^ 2 * x ^ 2 := by rw [hd]; ring
    have e2 : m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * y ^ 2 := by rw [hc]; ring
    have e3 : m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * z ^ 2 := by rw [hb]; ring
    have e4 : m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * w ^ 2 := by rw [ha]; ring
    calc m ^ 2 * (a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2))
        = m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) + m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) +
            m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) := by ring
      _ = (a * b * c * d) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by rw [e1, e2, e3]; ring
      _ = (a * b * c * d) ^ 2 * w ^ 2 := by rw [heq]
      _ = m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) := by rw [e4]
  have evena := even_smallest a w (by omega) x y z
    (by rw [← ha]; exact ⟨d,hd⟩) (by rw [← ha]; exact ⟨c,hc⟩)
    (by rw [← ha]; exact ⟨b,hb⟩) heq
  refine ⟨a,b,c,d,ha0,ab,bc,cd,evena,⟨w,ha.trans (mul_comm _ _)⟩,
    ⟨z,hb.trans (mul_comm _ _)⟩,⟨y,hc.trans (mul_comm _ _)⟩,
    ⟨x,hd.trans (mul_comm _ _)⟩,key,?_⟩
  rcases which with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_left hx0 (me.symm.trans hd))))
  · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left (by omega) (me.symm.trans hc))))
  · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left (by omega) (me.symm.trans hb)))
  · exact Or.inl (Nat.eq_of_mul_eq_mul_left (by omega) (me.symm.trans ha))

lemma Active.cases (h : (∃ v, m = v*t ∧ v ∈ quadElems m)) (hm : 0 < m) :
    (∃ b c d, 2 ∣ t ∧ t < b ∧ b < c ∧ c < d ∧ b ∣ m ∧ c ∣ m ∧ d ∣ m ∧ b^2*c^2*d^2 = t^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) ∨
    ∃ a c d, 0<a ∧ 2 ∣ a ∧ a ∣ m ∧ a<t ∧ a<c ∧ c<d ∧ t≠c ∧ t≠d ∧
      c ∣ m ∧ d ∣ m ∧ t^2*c^2*d^2 = a^2 * (t^2*c^2 + t^2*d^2 + c^2*d^2) := by
  obtain ⟨x,xt,act⟩ := h
  obtain ⟨a,b,c,d,ha,ab,bc,cd,ea,am,bm,cm,dm,e,h⟩ := indices hm xt act
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b,c,d,ea,ab,bc,cd,bm,cm,dm,e⟩
  · exact Or.inr ⟨a,c,d,ha,ea,am,ab,ab.trans bc,cd,bc.ne,(bc.trans cd).ne,cm,dm,e⟩
  · exact Or.inr ⟨a,b,d,ha,ea,am,ab.trans bc,ab,bc.trans cd,bc.ne',cd.ne,bm,dm,(Row.swap e)⟩
  · exact Or.inr ⟨a,b,c,ha,ea,am,ab.trans (bc.trans cd),ab,bc,
      (bc.trans cd).ne',cd.ne',bm,cm,(Row.swap (Row.flip e))⟩

lemma Active.odd (h : (∃ v, m = v*t ∧ v ∈ quadElems m)) (hm : 0 < m) (odd : ¬2 ∣ t) :
    ∃ a c d, 0<a ∧ 2 ∣ a ∧ a ∣ m ∧ a<t ∧ a<c ∧ c<d ∧ t≠c ∧ t≠d ∧
      c ∣ m ∧ d ∣ m ∧ t^2*c^2*d^2 = a^2 * (t^2*c^2 + t^2*d^2 + c^2*d^2) := by
  rcases Active.cases h hm with ⟨_,_,_,even,_⟩ | r
  · exact (odd even).elim
  · exact r

lemma clean_diff (e : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) (hc : 0 < c) (hd : 0 < d) (lt : a < b)
    (cb : (∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 3) ∨ (∀ p : ℕ, p.Prime → p ∣ a → p%4 ≠ 3)) : (∀ p : ℕ, p.Prime → p ∣ (b-a) → p%4 ≠ 3) := by
  obtain ⟨r,s,z,co,hr,_,_,he⟩ := Row.pair e hc hd
  intro l pl hl h3
  have eq : (b-a)*((b+a)*z^2) = (a*b)^2 * (r^2 + s^2) := by
    apply Nat.add_left_cancel (n := a^2*z^2)
    rw [← he]
    have hba := Nat.sub_add_cancel lt.le
    generalize b-a = k at *
    rw [← hba]; ring
  have tmp : l ∣ (a*b)^2 * (r^2 + s^2) :=
    eq ▸ hl.trans (dvd_mul_right _ _)
  have no : ¬ l ∣ b := by
    intro db
    rcases cb with cb|ca
    · exact cb l pl db h3
    · apply ca l pl _ h3
      exact (Nat.dvd_add_right hl).mp ((Nat.sub_add_cancel lt.le).symm ▸ db)
  have na : ¬ l ∣ a := by
    intro da
    exact no ((Nat.sub_add_cancel lt.le) ▸ dvd_add hl da)
  have bad := (pl.dvd_mul.mp tmp).resolve_right (no_inert co hr pl h3)
  exact (pl.dvd_mul.mp (pl.dvd_of_dvd_pow bad)).elim na no

lemma obstruction_split (h : (∃ v, m = v*b ∧ v ∈ quadElems m)) (hm : 0 < m)
    (odd : b % 2 = 1) (cl : (∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 3)) : 4 ∣ m := by
  obtain ⟨a,c,d,ha,da,am,ab,ac,cd,_,_,_,_,e⟩ := Active.odd h hm (by omega)
  have r := one_mod_four b odd cl
  have q := one_mod_four (b-a) (by omega) (clean_diff e (by omega) (by omega) ab (Or.inl cl))
  exact dvd_trans (show 4 ∣ a by omega) am
lemma clean_sum (e : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) (hc : 0 < c) (hd : 0 < d) (lt : a < b)
    (cb : (∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 3) ∨ (∀ p : ℕ, p.Prime → p ∣ a → p%4 ≠ 3)) : (∀ p : ℕ, p.Prime → p ∣ (b+a) → p%4 ≠ 3) := by
  obtain ⟨r,s,z,co,hr,_,_,he⟩ := Row.pair e hc hd
  intro l pl hl h3
  have eq : (b-a)*((b+a)*z^2) = (a*b)^2 * (r^2 + s^2) := by
    apply Nat.add_left_cancel (n := a^2*z^2)
    rw [← he]
    have hba := Nat.sub_add_cancel lt.le
    generalize b-a = k at *
    rw [← hba]; ring
  have tmp : l ∣ (a*b)^2 * (r^2 + s^2) :=
    eq ▸ ((hl.trans (dvd_mul_right (b+a) (z^2))).trans (dvd_mul_left _ (b-a)))
  have no : ¬ l ∣ b := by
    intro db
    rcases cb with cb|ca
    · exact cb l pl db h3
    · exact ca l pl ((Nat.dvd_add_right db).mp hl) h3
  have na : ¬ l ∣ a := by
    intro da
    exact no ((Nat.dvd_add_left da).mp hl)
  have bad := (pl.dvd_mul.mp tmp).resolve_right (no_inert co hr pl h3)
  exact (pl.dvd_mul.mp (pl.dvd_of_dvd_pow bad)).elim na no

lemma Clean.down (h : (∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 3)) (ab : a ∣ b) : (∀ p : ℕ, p.Prime → p ∣ a → p%4 ≠ 3) :=
  fun p hp ha => h p hp (ha.trans ab)

lemma Clean.odd_part (h : (∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 3)) {k : ℕ} (dv : k ∣ b) (n : ¬2*k ∣ b) :
    b % (4*k) = k := by
  obtain ⟨x,hx⟩ := dv
  have ox : x % 2 = 1 := by
    by_contra hv
    have d : 2 ∣ x := by omega
    apply n
    rw [hx,mul_comm k x]
    exact Nat.mul_dvd_mul d dvd_rfl
  have xc : (∀ p : ℕ, p.Prime → p ∣ x → p%4 ≠ 3) := Clean.down h ⟨k,hx.trans (mul_comm _ _)⟩
  have x4 := one_mod_four x ox xc
  have kp : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    rw [this,zero_mul] at hx
    exact n (hx.symm ▸ dvd_zero _)
  have d : x = 1+4*(x/4) := by omega
  have e : b = k + (4*k)*(x/4) := by
    calc b = k*x := hx
         _ = k*(1+4*(x/4)) := by rw [← d]
         _ = _ := by ring
  rw [e,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma coeff_two (e : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) (hc : 0 < c) (hd : 0 < d)
    (lt : a < b) (da : a % 4 = 2) (db : b % 4 = 2) :
    ¬64 ∣ (b-a)*(b+a) := by
  obtain ⟨r,s,z,co,hr,_,_,he⟩ := Row.pair e hc hd
  have eq : (b-a)*(b+a)*z^2 = (a*b)^2 * (r^2 + s^2) := by
    apply Nat.add_left_cancel (n := a^2*z^2)
    rw [← he]
    have hba := Nat.sub_add_cancel lt.le
    generalize b-a = k at *
    rw [← hba]; ring
  have no : ¬4 ∣ r^2+s^2 := by
    intro h
    have m := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod,sq4,sq4] at m
    have rr : 2 ∣ r := by omega
    have ss : 2 ∣ s := by omega
    exact (by decide : ¬2 ∣ 1) (co.gcd_eq_one ▸ Nat.dvd_gcd rr ss : 2 ∣ 1)
  intro h
  have dv := h.trans (dvd_mul_right _ (z^2))
  rw [eq] at dv
  obtain ⟨u,hu⟩ : 2 ∣ a := by omega
  obtain ⟨v,hv⟩ : 2 ∣ b := by omega
  have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ u by omega)).mul_right
    (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ v by omega))
  have co' : Nat.Coprime 4 ((u*v)^2) := (c2.pow_left 2).pow_right 2
  rw [hu,hv,show (2*u*(2*v))^2 = 16*((u*v)^2) by ring,mul_assoc] at dv
  exact no (co'.dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16) dv))

lemma twice_general (e : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) (hc : 0 < c) (hd : 0 < d)
    (lt : a < b) (da : 2 ∣ a) (a8 : ¬8 ∣ a)
    (cl : (∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 3) ∨ (∀ p : ℕ, p.Prime → p ∣ a → p%4 ≠ 3)) (hb : b % 8 = 2) : False := by
  have f := clean_diff e hc hd lt cl
  have g := clean_sum e hc hd lt cl
  have a2 : a % 4 = 2 := by
    by_contra v
    have := Clean.odd_part f (k := 2) (by omega) (by omega)
    omega
  have h := coeff_two e hc hd lt a2 (by omega)
  have nf : ¬16 ∣ b-a := fun k =>
    h (Nat.mul_dvd_mul k (show 4 ∣ b+a by omega))
  have ng : ¬16 ∣ b+a := fun k =>
    h (Nat.mul_dvd_mul (show 4 ∣ b-a by omega) k)
  by_cases y : 8 ∣ b-a
  · have := Clean.odd_part f (k := 8) y nf
    have := Clean.odd_part g (k := 4) (by omega) (by omega)
    omega
  · have := Clean.odd_part g (k := 8) (by omega) ng
    have := Clean.odd_part f (k := 4) (by omega) y
    omega

lemma twice_split (e : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) (hc : 0 < c) (hd : 0 < d)
    (lt : a < b) (da : 2 ∣ a) (a8 : ¬8 ∣ a)
    (cl : (∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 3)) (db : b % 4 = 2) : False :=
  twice_general e hc hd lt da a8 (Or.inl cl) (Clean.odd_part cl (k := 2) (by omega) (by omega))

lemma Thin.clean (h : (¬4 ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q%4=3 → q=3)) (d : a ∣ m) (ha : ¬3 ∣ a) : (∀ p : ℕ, p.Prime → p ∣ a → p%4 ≠ 3) := by
  intro q hq qa q3
  have eq := h.2 q hq (qa.trans d) q3
  exact ha (eq ▸ qa)

lemma Thin.legs (h : (¬4 ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q%4=3 → q=3)) (am : a ∣ m) (bm : b ∣ m) (ab : a < b) (da : 2 ∣ a)
    (hc : 0 < c) (hd : 0 < d) (e : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2)) : 3 ∣ b := by
  by_contra hb
  have cl := Thin.clean h bm hb
  have fa : ¬4 ∣ a := fun g => h.1 (g.trans am)
  have fb : ¬4 ∣ b := fun g => h.1 (g.trans bm)
  by_cases odd : b % 2 = 1
  · have := one_mod_four b odd cl
    have := one_mod_four (b-a) (by omega) (clean_diff e hc hd ab (Or.inl cl))
    omega
  · exact twice_split e hc hd ab da (by omega) cl (by omega)

-- From @perturbedmuffin, reduction #146706.
theorem quad_mem {m x y z w e : ℕ} (hm : m ≠ 0) (hx : x ∣ m) (hy : y ∣ m) (hz : z ∣ m)
    (hw : w ∣ m) (hxy : x < y) (hyz : y < z) (heq : x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2)
    (he : e = x ∨ e = y ∨ e = z ∨ e = w) : e ∈ quadElems m := by
  unfold quadElems
  rw [Finset.mem_filter]
  have hed : e ∣ m := by rcases he with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨Nat.mem_divisors.mpr ⟨hed, hm⟩, x, Nat.mem_divisors.mpr ⟨hx, hm⟩,
    y, Nat.mem_divisors.mpr ⟨hy, hm⟩, z, Nat.mem_divisors.mpr ⟨hz, hm⟩,
    w, Nat.mem_divisors.mpr ⟨hw, hm⟩, hxy, hyz, heq, he⟩

lemma box_indices {x y z w : ℕ} (hm : 0 < m) (hx0 : 0 < x)
    (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (heq : x^2+y^2+z^2=w^2) (ha : m = w*a) (hb : m = z*b) (hc : m = y*c)
    (hd : m = x*d) : 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ 2 ∣ a ∧ b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2) := by
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at ha; omega)
  have ab : a < b := by nlinarith
  have bc : b < c := by nlinarith
  have cd : c < d := by nlinarith
  have key : b^2*c^2*d^2 = a^2 * (b^2*c^2 + b^2*d^2 + c^2*d^2) := by
    symm
    have hm2 : 0 < m ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hm2
    have e1 : m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) = (a * b * c * d) ^ 2 * x ^ 2 := by rw [hd]; ring
    have e2 : m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * y ^ 2 := by rw [hc]; ring
    have e3 : m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * z ^ 2 := by rw [hb]; ring
    have e4 : m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * w ^ 2 := by rw [ha]; ring
    calc m ^ 2 * (a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2))
        = m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) + m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) +
            m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) := by ring
      _ = (a * b * c * d) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by rw [e1, e2, e3]; ring
      _ = (a * b * c * d) ^ 2 * w ^ 2 := by rw [heq]
      _ = m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) := by rw [e4]
  have evena := even_smallest a w (by omega) x y z
    (by rw [← ha]; exact ⟨d,hd⟩) (by rw [← ha]; exact ⟨c,hc⟩)
    (by rw [← ha]; exact ⟨b,hb⟩) heq
  exact ⟨ha0,ab,bc,cd,evena,key⟩

lemma Thin.top {W x y z w : ℕ} (h : (¬4 ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q%4=3 → q=3)) (hm : 0 < m)
    (last : ∀ l ∈ quadElems m, l ≤ W) (ub : W < 3*w)
    (hx : x ∣ m) (hy : y ∣ m) (hz : z ∣ m) (hw : w ∣ m)
    (hx0 : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (heq : x^2+y^2+z^2=w^2) :
    w ≤ W ∧ ∃ a : ℕ, m = w*a ∧ 2 ∣ a ∧ ¬3 ∣ a := by
  refine ⟨last w (quad_mem hm.ne' hx hy hz hw hxy hyz heq (by simp)),?_⟩
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb⟩ := hz
  obtain ⟨c,hc⟩ := hy
  obtain ⟨d,hd⟩ := hx
  obtain ⟨ha0,ab,bc,cd,ea,e⟩ := box_indices hm hx0 hxy hyz hzw heq ha hb hc hd
  refine ⟨a,ha,ea,?_⟩
  intro da
  have am : a ∣ m := ⟨w,ha.trans (mul_comm _ _)⟩
  have db := Thin.legs h am (b := b) ⟨z,hb.trans (mul_comm _ _)⟩ ab ea (by omega) (by omega) e
  have dc := Thin.legs h am (b := c) ⟨y,hc.trans (mul_comm _ _)⟩ (by omega) ea
    (by omega) (by omega) (Row.swap e)
  have dd := Thin.legs h am (b := d) ⟨x,hd.trans (mul_comm _ _)⟩ (by omega) ea
    (by omega) (by omega) (Row.swap (Row.flip e))
  have mul {n k : ℕ} (eq : m = n*k) (dv : 3 ∣ k) : 3*n ∣ m := by
    obtain ⟨j,hj⟩ := dv
    exact ⟨j,by rw [eq,hj]; ring⟩
  exact ub.not_ge (last _ (quad_mem hm.ne' (mul hd dd) (mul hc dc) (mul hb db) (mul ha da)
    (by omega) (by omega) (by nlinarith only [heq]) (Or.inr (Or.inr (Or.inr rfl)))))

lemma Thin.max_prime {W : ℕ} (h : (¬4 ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q%4=3 → q=3)) (hm : 0 < m) (hW : W ∈ quadElems m)
    (last : ∀ l ∈ quadElems m, l ≤ W)
    (full : ∀ l : ℕ, l ∣ m → l < W → l ∈ quadElems m) :
    ∃ k : ℕ, W = 3^(k+1) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,which⟩ := box hm hW
  have le : W ≤ w := by omega
  obtain ⟨wl,a,ha,da,na⟩ := Thin.top h hm last (by omega) hx hy hz hw x0 xy yz zw eq
  have ew : w = W := by omega
  subst w
  have ow : ¬2 ∣ W := by
    intro dw
    exact h.1 (ha.symm ▸ Nat.mul_dvd_mul dw da : 4 ∣ m)
  obtain ⟨u,hu⟩ := da
  have ou : ¬2 ∣ u := by
    intro dv
    have d4 : 4 ∣ a := by omega
    exact h.1 (d4.trans ⟨W,ha.trans (mul_comm _ _)⟩)
  have nu : ¬3 ∣ u := fun h => na (h.trans ⟨2,hu.trans (mul_comm _ _)⟩)
  have only (q : ℕ) (pq : q.Prime) (dq : q ∣ W) : q = 3 := by
    by_contra q3
    have q2 : q ≠ 2 := fun e => ow (e ▸ dq)
    have oq := pq.eq_two_or_odd
    have lq := pq.two_le
    obtain ⟨t,ht⟩ := dq
    have tp : 0 < t := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at ht; omega)
    have mt : m = 2*t*(q*u) := by rw [ha,ht,hu]; ring
    have hlt : 2*t < W := by rw [ht]; exact Nat.mul_lt_mul_of_pos_right (by omega) tp
    have act : (∃ v, m = v*(q*u) ∧ v ∈ quadElems m) := ⟨2*t,mt,full _ ⟨q*u,mt⟩ hlt⟩
    have no3 : ¬3 ∣ q := by
      intro g
      have := pq.eq_one_or_self_of_dvd 3 g
      omega
    have co : (∀ p : ℕ, p.Prime → p ∣ (q*u) → p%4 ≠ 3) := Thin.clean h ⟨2*t,mt.trans (mul_comm _ _)⟩
      (fun f => (Nat.prime_three.dvd_mul.mp f).elim no3 nu)
    have odd : (q*u)%2 = 1 := by rw [Nat.mul_mod, show q%2 = 1 by omega, show u%2 = 1 by omega]
    exact h.1 (obstruction_split act hm odd co)
  have pw := Nat.eq_prime_pow_of_unique_prime_dvd (show W ≠ 0 by omega)
    (p := 3) (fun {q} => only q)
  rcases Nat.eq_zero_or_pos W.primeFactorsList.length with f|f
  · rw [f,pow_zero] at pw; omega
  exact ⟨W.primeFactorsList.length-1, by rwa [Nat.sub_add_cancel f]⟩

lemma five_three {x y k : ℕ} (e : x^2+y^2 = 5*(3^k)^2) :
    x = 2*3^k ∨ y = 2*3^k := by
  induction k generalizing x y with
  | zero =>
    norm_num at e ⊢
    have ux : x ≤ 2 := by nlinarith
    have uy : y ≤ 2 := by nlinarith
    interval_cases x <;> interval_cases y <;> norm_num at *
  | succ k ih =>
    rw [pow_succ 3 k] at e ⊢
    have md := congrArg (fun q : ℕ => q % 3) e
    change _ % 3 = _ % 3 at md
    rw [Nat.add_mod,sq3,sq3,Nat.mul_mod,sq3, if_pos (dvd_mul_left _ _)] at md
    have both : 3 ∣ x ∧ 3 ∣ y := by
      split_ifs at md
      exact ⟨by assumption,by assumption⟩
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := both
    have h : u^2+v^2 = 5*(3^k)^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
      convert e using 1 <;> ring
    rcases ih h with h | h <;> omega

theorem Thin.gap (h : (¬4 ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q%4=3 → q=3)) (hm : 0 < m) (ne : (quadElems m).Nonempty) :
    ∃ e f : ℕ, e ∈ quadElems m ∧ f ∣ m ∧ f < e ∧ f ∉ quadElems m := by
  let W := (quadElems m).max' ne
  have hW : W ∈ quadElems m := Finset.max'_mem _ ne
  have last : ∀ l ∈ quadElems m, l ≤ W := fun l hl => Finset.le_max' _ l hl
  by_contra! no
  have full : ∀ l : ℕ, l ∣ m → l < W → l ∈ quadElems m := fun l dl hl => no W l hW dl hl
  obtain ⟨k,pk⟩ := Thin.max_prime h hm hW last full
  rw [pow_succ, mul_comm] at pk
  have dv := (Nat.mem_divisors.mp ((Finset.mem_filter.mp hW).1)).1
  have atwo : 2 ∣ m := by
    obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,which⟩ := box hm hW
    obtain ⟨a,ma⟩ := hw
    have two := even_smallest a w (by omega) x y z (by rwa [← ma]) (by rwa [← ma])
      (by rwa [← ma]) eq
    exact two.trans ⟨w,ma.trans (mul_comm _ _)⟩
  have cp : Nat.Coprime 2 (3^k) := (show Nat.Coprime 2 3 by decide).pow_right _
  have small : 2*3^k ∈ quadElems m :=
    full _ (cp.mul_dvd_of_dvd_of_dvd atwo ((show 3^k ∣ W from
      ⟨3,pk.trans (mul_comm _ _)⟩).trans dv)) (by have : 0 < 3^k := pow_pos (by decide) _; omega)
  obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,which⟩ := box hm small
  have l : 2*3^k ≤ w := by omega
  have pos : 0 < 3^k := by positivity
  obtain ⟨wl,a,ha,_,na⟩ := Thin.top h hm last (by omega) hx hy hz hw x0 xy yz zw eq
  have co : W.Coprime a := by
    rw [pk,← pow_succ']
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr na).pow_left _
  have hwW := co.dvd_of_dvd_mul_right (show W ∣ w*a by rwa [← ha])
  have we := (Nat.le_of_dvd (show 0 < w by omega) hwW).antisymm wl
  rw [← we,pk] at eq
  rcases which with h0|h0|h0|h0
  · have := five_three (x := y) (y := z) (k := k) (by rw [← h0] at eq; nlinarith only [eq])
    omega
  · have := five_three (x := x) (y := z) (k := k) (by rw [← h0] at eq; nlinarith only [eq])
    omega
  · have := five_three (x := x) (y := y) (k := k) (by rw [← h0] at eq; nlinarith only [eq])
    omega
  · omega

lemma sq8 (n : ℕ) : n ^ 2 % 8 = if n % 2 = 1 then 1 else if n % 4 = 2 then 4 else 0 := by
  rw [Nat.pow_mod]
  have hb : n % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8), ← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8)]
  interval_cases n % 8 <;> rfl

/-- A box through a length of valuation 1 projects to half the modulus. -/
lemma project_box {n e : ℕ} (hn : 0 < n) (even : 2 ∣ n) (en : e % 4 = 2)
    (act : e ∈ quadElems (2*n)) :
    ∃ r ∈ quadElems n, e = r ∨ e = 2*r := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,et⟩ := box (by omega) act
  by_cases ev : 2 ∣ w
  · have mod4 := congrArg (fun t : ℕ => t % 4) eq
    change (x^2+y^2+z^2)%4 = w^2%4 at mod4
    rw [Nat.add_mod, Nat.add_mod (x^2), sq4, sq4, sq4, sq4] at mod4
    obtain ⟨W,rfl⟩ := ev
    obtain ⟨X,rfl⟩ : 2 ∣ x := by omega
    obtain ⟨Y,rfl⟩ : 2 ∣ y := by omega
    obtain ⟨Z,rfl⟩ : 2 ∣ z := by omega
    have strip {r : ℕ} (d : 2*r ∣ 2*n) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d
    refine ⟨e/2,quad_mem hn.ne' (strip hx) (strip hy) (strip hz) (strip hw)
      (by omega) (by omega) (by nlinarith only [eq]) (by omega),Or.inr (by omega)⟩
  · have mod8 := congrArg (fun t : ℕ => t % 8) eq
    change (x^2+y^2+z^2)%8 = w^2%8 at mod8
    rw [Nat.add_mod, Nat.add_mod (x^2), sq8, sq8, sq8, sq8, if_pos (show w%2=1 by omega)] at mod8
    have nf : ¬4 ∣ x ∧ ¬4 ∣ y ∧ ¬4 ∣ z := by
      split_ifs at mod8 <;> omega
    have strip {r : ℕ} (d : r ∣ 2*n) (f : ¬4 ∣ r) : r ∣ n := by
      obtain ⟨s,hs⟩ := d
      have es : 2 ∣ s := by
        by_contra v
        have h : 4 ∣ r*s := by rw [← hs]; omega
        have cs := Nat.prime_two.coprime_iff_not_dvd.mpr v
        exact f ((show Nat.Coprime 4 s from cs.pow_left 2).dvd_of_dvd_mul_right h)
      obtain ⟨t,ht⟩ := es
      exact ⟨t, Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
        (hs.trans (by rw [ht]; ring))⟩
    exact ⟨e,quad_mem hn.ne' (strip hx nf.1) (strip hy nf.2.1) (strip hz nf.2.2)
      (strip hw (by omega)) xy yz eq et,Or.inl rfl⟩

lemma Thin.force_diagonal {n r : ℕ} (h : (¬4 ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q%4=3 → q=3)) (hn : 0 < n)
    (act : r ∈ quadElems n) (full : ¬3*r ∣ n) :
    ∃ x y z : ℕ, x ∣ n ∧ y ∣ n ∧ z ∣ n ∧
      0 < x ∧ x < y ∧ y < z ∧ z < r ∧ x^2+y^2+z^2=r^2 ∧ ¬2 ∣ r := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,et⟩ := box hn act
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb⟩ := hz
  obtain ⟨c,hc⟩ := hy
  obtain ⟨d,hd⟩ := hx
  obtain ⟨ha0,ab,bc,cd,ea,e⟩ := box_indices hn x0 xy yz zw eq ha hb hc hd
  have am : a ∣ n := ⟨w,ha.trans (mul_comm _ _)⟩
  have leg {u : ℕ} (h0 : n = r*u) (du : 3 ∣ u) : False := by
    obtain ⟨j,hj⟩ := du
    exact full ⟨j,by rw [h0,hj]; ring⟩
  rcases et with rfl|rfl|rfl|rfl
  · exact (leg hd (Thin.legs h am ⟨r,hd.trans (mul_comm _ _)⟩
      (by omega) ea (by omega) (by omega) (Row.swap (Row.flip e)))).elim
  · exact (leg hc (Thin.legs h am ⟨r,hc.trans (mul_comm _ _)⟩
      (by omega) ea (by omega) (by omega) (Row.swap e))).elim
  · exact (leg hb (Thin.legs h am ⟨r,hb.trans (mul_comm _ _)⟩
      ab ea (by omega) (by omega) e)).elim
  · refine ⟨x,y,z,⟨d,hd⟩,⟨c,hc⟩,⟨b,hb⟩,x0,xy,yz,zw,eq,?_⟩
    exact fun dv => h.1 (ha.symm ▸ Nat.mul_dvd_mul dv ea : 4 ∣ n)

lemma Thin.force_power {n : ℕ} (h : (¬4 ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q%4=3 → q=3)) (hn : 0 < n) (ev : 2 ∣ n)
    (two : 2 ∈ quadElems (2*n))
    (down : ∀ a ∈ quadElems (2*n), ∀ b : ℕ, b ∣ 2*n → b < a → b ∈ quadElems (2*n)) :
    ∃ k x y z : ℕ, 3^k ∣ n ∧ ¬3^(k+1) ∣ n ∧ x ∣ n ∧ y ∣ n ∧ z ∣ n ∧
      0 < x ∧ x < y ∧ y < z ∧ z < 3^k ∧ x^2+y^2+z^2=(3^k)^2 := by
  obtain ⟨r,hr,_⟩ := project_box hn ev (by decide : 2%4=2) two
  obtain ⟨k,t,nt,ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
  have pd : 3^k ∣ n := ⟨t,ht⟩
  have pn : ¬3^(k+1) ∣ n := by
    rw [pow_succ]
    intro dv
    rw [ht] at dv
    exact nt (Nat.dvd_of_mul_dvd_mul_left (by positivity) dv)
  let W := (quadElems n).max' ⟨r,hr⟩
  have hW : W ∈ quadElems n := Finset.max'_mem _ _
  have last : ∀ l ∈ quadElems n, l ≤ W := fun l hl => Finset.le_max' _ l hl
  obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,which⟩ := box hn hW
  obtain ⟨wl,a,ha,_,na⟩ := Thin.top h hn last (by omega) hx hy hz hw x0 xy yz zw eq
  have dw : 3^k ∣ w := ((Nat.prime_three.coprime_iff_not_dvd.mpr na).pow_left k).dvd_of_dvd_mul_right
    (show 3^k ∣ w*a by rwa [← ha])
  have le := Nat.le_of_dvd (show 0<w by omega) dw
  have big : 2*w ∈ quadElems (2*n) :=
    quad_mem (by omega) (mul_dvd_mul_left 2 hx) (mul_dvd_mul_left 2 hy) (mul_dvd_mul_left 2 hz)
      (mul_dvd_mul_left 2 hw) (by omega) (by omega) (by nlinarith only [eq]) (by simp)
  have pos : 0 < 3^k := by positivity
  have mid : 2*3^k ∈ quadElems (2*n) := by
    rcases le.eq_or_lt with hl|hl
    · rwa [hl]
    · exact down _ big _ (mul_dvd_mul_left 2 pd) (by omega)
  have pp : ¬2 ∣ 3^k :=
    Nat.prime_two.coprime_iff_not_dvd.mp ((show Nat.Coprime 2 3 by decide).pow_right _)
  obtain ⟨u,hu,eu⟩ := project_box hn ev (by omega) mid
  have nf : ¬3*u ∣ n := by
    intro g
    apply pn
    rw [pow_succ']
    exact dvd_trans (mul_dvd_mul_left _ (show 3^k ∣ u by
      rcases eu with ev'|ev'
      · exact ⟨2,ev'.symm.trans (mul_comm _ _)⟩
      · have : 3^k = u := by omega
        exact this ▸ dvd_rfl)) g
  obtain ⟨X,Y,Z,p,q,s,b,c,d,e,f,odd⟩ := Thin.force_diagonal h hn hu nf
  have he : u = 3^k := by omega
  subst u
  exact ⟨k,X,Y,Z,pd,pn,p,q,s,b,c,d,e,f⟩

lemma small_diag (x y z w : ℕ) (hx : 0 < x) (xy : x < y) (yz : y < z)
    (zw : z < w) (_nx : ¬4 ∣ x) (ny : ¬4 ∣ y) (_nz : ¬4 ∣ z)
    (eq : x^2+y^2+z^2=w^2) (pw : w = 1 ∨ w = 3 ∨ w = 9) : False := by
  have check : ∀ a b c : Fin 9, 0 < a.val → a.val < b.val → b.val < c.val →
      ¬4 ∣ b.val → a.val^2+b.val^2+c.val^2 ≠ 81 := by decide
  rcases pw with rfl|rfl|rfl
  · omega
  · omega
  · exact check ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ hx xy yz ny eq

/-- Without an extra prime congruent to 3 mod 4, every such modulus contains
a box of diagonal 3^k in the half modulus, for k the full 3-adic order.
In particular 108 divides m. -/
theorem power_diagonal (hm : 0 < m) (n8 : ¬8 ∣ m) (ne : (quadElems m).Nonempty)
    (down : ∀ a ∈ quadElems m, ∀ b : ℕ, b ∣ m → b < a → b ∈ quadElems m)
    (only : ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 3 → q = 3) :
    108 ∣ m ∧ ∃ k x y z : ℕ, 3 ≤ k ∧ 3^k ∣ m ∧ ¬3^(k+1) ∣ m ∧
      x ∣ m/2 ∧ y ∣ m/2 ∧ z ∣ m/2 ∧ 0 < x ∧ x < y ∧ y < z ∧ z < 3^k ∧
        x^2+y^2+z^2=(3^k)^2 := by
  have dm : 4 ∣ m := by
    by_contra v
    obtain ⟨e,f,he,hf,l,nf⟩ := Thin.gap (m:=m) ⟨v,only⟩ hm ne
    exact nf (down e he f hf l)
  have two : 2 ∈ quadElems m := by
    obtain ⟨e,he⟩ := ne
    obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,_⟩ := box hm he
    exact down _ (quad_mem hm.ne' hx hy hz hw xy yz eq (e:=w) (by simp)) 2 (by omega) (by omega)
  obtain ⟨n,rfl⟩ : 2 ∣ m := by omega
  have hn : (¬4 ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q%4=3 → q=3) :=
    ⟨by omega,fun q hp hq v => only q hp (hq.trans (dvd_mul_left _ _)) v⟩
  obtain ⟨k,x,y,z,pd,pn,hx,hy,hz,x0,xy,yz,zw,eq⟩ :=
    Thin.force_power hn (by omega) (by omega) two down
  have k3 : 3 ≤ k := by
    by_contra! h
    apply small_diag _ _ _ _ x0 xy yz zw (fun d => hn.1 (d.trans hx)) (fun d => hn.1 (d.trans hy))
      (fun d => hn.1 (d.trans hz)) eq
    interval_cases k <;> norm_num
  have cp : Nat.Coprime 27 4 := by decide
  have tot : 3^k ∣ 2*n := pd.trans (dvd_mul_left _ _)
  have dvd27 : 27 ∣ 2*n := (show 3^3 ∣ 3^k from pow_dvd_pow _ k3).trans tot
  have big : 108 ∣ 2*n := cp.mul_dvd_of_dvd_of_dvd dvd27 dm
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  refine ⟨big,k,x,y,z,k3,tot,?_,hx,hy,hz,x0,xy,yz,zw,eq⟩
  exact fun q => pn (((show Nat.Coprime 3 2 by decide).pow_left _).dvd_of_dvd_mul_left q)

lemma Thin.exclude {W r : ℕ} (h : (¬4 ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q%4=3 → q=3)) (hm : 0 < m)
    (last : ∀ l ∈ quadElems m, l ≤ W)
    (act : r ∈ quadElems m) (hb : m = r*b) (db : 3 ∣ b)
    (res : b%4=1 ∨ b%8=2) : 3*r ≤ W := by
  by_contra! lg
  obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,et⟩ := box hm act
  obtain ⟨_,i,hi,da,na⟩ := Thin.top h hm last (by omega) hx hy hz hw x0 xy yz zw eq
  have im : i ∣ m := ⟨w,hi.trans (mul_comm _ _)⟩
  have ca := Thin.clean h im na
  have ia : ¬4 ∣ i := fun d => h.1 (d.trans im)
  have no {u v t : ℕ} (lt : i < u) (vp : 0<v) (tp : 0<t)
      (row : u^2*v^2*t^2 = i^2 * (u^2*v^2 + u^2*t^2 + v^2*t^2)) (du : m = r*u) : False := by
    have hu := Nat.eq_of_mul_eq_mul_left (show 0<r by omega) (du.symm.trans hb)
    subst u
    rcases res with f|f
    · have := one_mod_four (b-i) (by omega) (clean_diff row vp tp lt (Or.inr ca))
      omega
    · exact twice_general row vp tp lt da (by omega) (Or.inr ca) f
  obtain ⟨B,hB⟩ := hz
  obtain ⟨C,hC⟩ := hy
  obtain ⟨F,hF⟩ := hx
  obtain ⟨ha,ab,bc,cd,_,e⟩ := box_indices hm x0 xy yz zw eq hi hB hC hF
  rcases et with rfl|rfl|rfl|rfl
  · exact no (by omega) (by omega) (by omega) (Row.swap (Row.flip e)) hF
  · exact no (by omega) (by omega) (by omega) (Row.swap e) hC
  · exact no ab (by omega) (by omega) e hB
  · have eqb := Nat.eq_of_mul_eq_mul_left (show 0<r by omega) (hb.symm.trans hi)
    exact na (eqb ▸ db)

/-- The factor-three interval starting at half the least active coindex in
the half modulus cannot contain any divisor congruent to 9 modulo 12. -/
theorem Thin.gap_interval {n D s : ℕ} (h : (¬4 ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q%4=3 → q=3)) (hn : 0 < n) (ev : 2 ∣ n)
    (last : ∀ l ∈ quadElems n, l ≤ D)
    (big : 2*D ∈ quadElems (2*n))
    (down : ∀ a ∈ quadElems (2*n), ∀ b : ℕ, b ∣ 2*n → b < a → b ∈ quadElems (2*n))
    (div : s ∣ n) (res : s%12=9) (lo : n ≤ 2*D*s) (hi : 2*D*s < 3*n) : False := by
  obtain ⟨v,hv⟩ := div
  have sp : 0<s := by omega
  have vp : 0<v := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at hv; omega)
  have so : ¬2 ∣ s := by omega
  have de := (Nat.prime_two.dvd_mul.mp (show 2 ∣ s*v by rwa [← hv])).resolve_left so
  have nd : ¬4 ∣ v := fun d => h.1 (d.trans ⟨s,hv.trans (mul_comm _ _)⟩)
  have le : v ≤ 2*D := le_of_mul_le_mul_right (by rwa [mul_comm v,← hv]) sp
  have up : 2*D < 3*v := lt_of_mul_lt_mul_right (by rwa [mul_assoc 3 v, mul_comm v,← hv]) sp.le
  have act : v ∈ quadElems (2*n) := by
    rcases le.eq_or_lt with rfl|lt
    · exact big
    · exact down _ big _ ((show v ∣ n from ⟨s,hv.trans (mul_comm _ _)⟩).trans
        (dvd_mul_left _ _)) lt
  obtain ⟨e,he,eq⟩ := project_box hn ev (by omega) act
  rcases eq with rfl | rfl
  · have := Thin.exclude h hn last he (hv.trans (mul_comm _ _)) (by omega) (by omega)
    omega
  · have := Thin.exclude h hn last he (b:=2*s) (by rw [hv]; ring) (by omega) (by omega)
    omega

lemma large_inert {n : ℕ} (p7 : ¬7 ∣ n)
    (mixed : ¬ ∀ q : ℕ, q.Prime → q ∣ n → q%4=3 → q=3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q%4=3 ∧ 11 ≤ q := by
  push Not at mixed
  obtain ⟨q,hq,d,r,neq⟩ := mixed
  have ne : q ≠ 7 := fun f => p7 (f ▸ d)
  exact ⟨q,hq,d,r,by omega⟩

lemma first_layer (first : H1) {n D : ℕ} (hn : 0 < n) (n6 : 6 ∣ n)
    (n4 : ¬4 ∣ n) (n7 : ¬7 ∣ n) (hD : D ∈ quadElems n)
    (last : ∀ r ∈ quadElems n, r ≤ D) (cap : 10*D < n) :
    ∃ r : ℕ, r ∣ n ∧ r < D ∧ r ∉ quadElems n := by
  by_cases only : ∀ q : ℕ, q.Prime → q ∣ n → q%4=3 → q=3
  · obtain ⟨e,f,he,hf,lt,nf⟩ := Thin.gap (m:=n) ⟨n4,only⟩ hn ⟨D,hD⟩
    exact ⟨f,hf,lt.trans_le (last _ he),nf⟩
  by_contra! none
  have cover (r : ℕ) (rd : r ∣ n) (le : r ≤ D) : r ∈ quadElems n := by
    rcases le.eq_or_lt with rfl|lt
    · exact hD
    · exact none r rd lt
  have dpos := (Nat.mem_divisors.mp ((Finset.mem_filter.mp hD).1)).1
  have dp := Nat.pos_of_dvd_of_pos dpos hn
  have one := cover 1 (one_dvd _) dp
  have key (s : ℕ) (ds : s ∣ n) (odd : s%2=1)
      (cl : ∀ p : ℕ, p.Prime → p ∣ s → p%4 ≠ 3) : D*s < n := by
    by_contra! le
    obtain ⟨v,hv⟩ := ds
    have vl : v ≤ D := le_of_mul_le_mul_right (by rwa [mul_comm v,← hv]) (by omega : 0<s)
    have vd : v ∣ n := ⟨s,hv.trans (mul_comm _ _)⟩
    have e : (∃ v, n = v*s ∧ v ∈ quadElems n) := ⟨v,hv.trans (mul_comm _ _),cover v vd vl⟩
    exact n4 (obstruction_split e hn odd cl)
  obtain ⟨r,dr,lt,nr⟩ := first n D hn n6 n4 n7 (large_inert n7 only) one hD last cap key
  exact nr (none r dr lt)

lemma lift_box {n r : ℕ} (hn : 0 < n) (act : r ∈ quadElems n) :
    2*r ∈ quadElems (2*n) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,et⟩ := box hn act
  exact quad_mem (by omega) (mul_dvd_mul_left 2 hx) (mul_dvd_mul_left 2 hy) (mul_dvd_mul_left 2 hz)
      (mul_dvd_mul_left 2 hw) (by omega) (by omega) (by nlinarith only [eq]) (by omega)

lemma odd_uncovered {n W : ℕ} (hn : 0 < n)
    (full : ∀ e : ℕ, e ∣ 2*n → e < W → e ∈ quadElems (2*n))
    (miss : ∃ r e : ℕ, r ∣ n ∧ r ∉ quadElems n ∧
    ((r%2=1 ∧ e=r) ∨ (2 ∣ r ∧ e=2*r)) ∧ e < W ∧
    ∀ x y z w : ℕ, x ∣ 2*n → y ∣ 2*n → z ∣ 2*n → w ∣ 2*n →
      x < y → y < z → x^2+y^2+z^2=w^2 → w%2=1 →
      ¬(e=x ∨ e=y ∨ e=z ∨ e=w)) : False := by
  obtain ⟨r,e,dr,nr,link,lt,skip⟩ := miss
  have ed : e ∣ 2*n := by
    rcases link with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact dr.trans (dvd_mul_left _ _)
    · exact mul_dvd_mul_left _ dr
  obtain ⟨x,y,z,w,hx,hy,hz,hw,x0,xy,yz,zw,eq,et⟩ := box (by omega) (full e ed lt)
  have ew : 2 ∣ w := by
    by_contra v
    exact skip _ _ _ _ hx hy hz hw xy yz eq (by omega) et
  have mod4 := congrArg (fun t : ℕ => t % 4) eq
  change (x^2+y^2+z^2)%4 = w^2%4 at mod4
  rw [Nat.add_mod, Nat.add_mod (x^2), sq4, sq4, sq4, sq4] at mod4
  obtain ⟨u,rfl⟩ := ew
  obtain ⟨a,rfl⟩ : 2 ∣ x := by omega
  obtain ⟨b,rfl⟩ : 2 ∣ y := by omega
  obtain ⟨c,rfl⟩ : 2 ∣ z := by omega
  have strip {t : ℕ} (d : 2*t ∣ 2*n) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) d
  exact nr (quad_mem hn.ne' (strip hx) (strip hy) (strip hz) (strip hw)
    (by omega) (by omega) (by nlinarith only [eq]) (by omega))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a335654_R1_H1_R1.H1 := by
  intro first mixed pure m hm m6 m7 m8 _ one cap
  let W := (quadElems m).max' ⟨1,one⟩
  have hw : W ∈ quadElems m := Finset.max'_mem _ _
  have last : ∀ l ∈ quadElems m, l ≤ W := fun l hl => Finset.le_max' _ l hl
  have wc := cap W hw
  by_cases m4 : 4 ∣ m
  swap
  · obtain ⟨r,dr,lt,nr⟩ := first_layer first hm m6 m4 m7 hw last wc
    exact ⟨W,r,hw,dr,lt,nr⟩
  by_contra! down
  obtain ⟨n,rfl⟩ : 2 ∣ m := by omega
  have hn : 0 < n := by omega
  have n6 : 6 ∣ n := by omega
  have n4 : ¬4 ∣ n := by omega
  have n7 : ¬7 ∣ n := by omega
  have full : ∀ r : ℕ, r ∣ 2*n → r ≤ W → r ∈ quadElems (2*n) := by
    intro r d l
    rcases l.eq_or_lt with rfl|lr
    · exact hw
    · exact down W r hw d lr
  have two : 2 ∈ quadElems (2*n) := by
    obtain ⟨x,y,z,w,hx,hy,hz,hv,x0,xy,yz,zw,eq,_⟩ := box hm one
    exact down _ _ (quad_mem hm.ne' hx hy hz hv xy yz eq (e:=w) (by simp))
      (by omega) (by omega)
  obtain ⟨r,hr,_⟩ := project_box hn (by omega) (by decide : 2%4=2) two
  let D := (quadElems n).max' ⟨r,hr⟩
  have hd : D ∈ quadElems n := Finset.max'_mem _ _
  have top : ∀ v ∈ quadElems n, v ≤ D := fun v hv => Finset.le_max' _ v hv
  have big := lift_box hn hd
  have dw := last _ big
  have gap := first_layer first hn n6 n4 n7 hd top (by omega)
  have project (u : ℕ) (d : u ∣ n) (odd : u%2=1) (le : 2*u ≤ W) :
      u ∈ quadElems n ∨ 2*u ∈ quadElems n := by
    obtain ⟨v,hv,eq⟩ := project_box hn (by omega) (by omega) (full _ (mul_dvd_mul_left 2 d) le)
    rcases eq with h|h
    · exact Or.inr (h.symm ▸ hv)
    · have he : u=v := by omega
      exact Or.inl (he.symm ▸ hv)
  apply odd_uncovered hn (W:=W) (fun u d l => full u d l.le)
  by_cases only : ∀ q : ℕ, q.Prime → q ∣ n → q%4=3 → q=3
  swap
  · exact mixed n D W hn n6 n4 n7 one hw last wc hd top dw gap project (large_inert n7 only)
  have only2 (q : ℕ) (pq : q.Prime) (d : q ∣ 2*n) (r : q%4=3) : q=3 :=
    only q pq ((pq.dvd_mul.mp d).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0<2) h
      omega)) r
  have init : ∀ a ∈ quadElems (2*n), ∀ b : ℕ, b ∣ 2*n → b < a → b ∈ quadElems (2*n) :=
    fun a ha b db lt => down a b ha db lt
  obtain ⟨dm,k,x,y,z,k3,pd,pn,hx,hy,hz,rest⟩ :=
    power_diagonal hm m8 ⟨1,one⟩ init only2
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)] at hx hy hz
  have div := ((show Nat.Coprime 3 2 by decide).pow_left _).dvd_of_dvd_mul_left pd
  have no : ¬3^(k+1) ∣ n := fun h => pn (h.trans (dvd_mul_left _ _))
  refine pure n D W hn n6 n4 n7 one hw last wc hd top dw gap project only (by omega)
    ⟨k,x,y,z,k3,div,no,hx,hy,hz,rest⟩ ?_
  intro s d res
  by_contra! bad
  exact Thin.gap_interval (n:=n) ⟨n4,only⟩ hn (by omega) top big init d res bad.1 bad.2

end OMA.R_oeis_a335654_R1_H1_R1_H1_R1
