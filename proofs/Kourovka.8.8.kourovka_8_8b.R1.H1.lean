import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1
import Mathlib

/-!
Finite marked models of arbitrary radius. We use a diagonal element and
a transvection, replacing the latter generator by a long diagonal twist.
In a short word this excludes a nonzero pure transvection after cyclic
reduction. Alternating products have nonzero discriminant by reduction of
their cleared numerators at an auxiliary prime. We then choose a prime
where all these discriminants split simultaneously.
-/

namespace LocalBalls
open Matrix Filter
noncomputable section

abbrev S (K : Type) [CommRing K] := Matrix.SpecialLinearGroup (Fin 2) K
abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K

variable {K : Type} [Field K]

def diag (x : K) (h : x ≠ 0) : S K :=
  ⟨!![x,0;0,x⁻¹], by simp [det_fin_two,h]⟩
def tr (x : K) : S K :=
  ⟨!![1+x,x;-x,1-x], by simp [det_fin_two]; ring⟩
def up (x : K) : S K :=
  ⟨!![1,x;0,1], by simp [det_fin_two]⟩
def lo (x : K) : S K :=
  ⟨!![1,0;x,1], by simp [det_fin_two]⟩

theorem val_mul (g h : S K) : (g*h).val = g.val * h.val := rfl
theorem val_inv (g : S K) : (g⁻¹).val = g.val.adjugate := rfl
theorem val_one : (1 : S K).val = 1 := rfl

theorem tr_add (x y : K) : tr (x+y) = tr x * tr y := by
  apply Subtype.ext
  rw [val_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tr] <;> ring
theorem tr_int (x : K) (n : ℤ) : tr x ^ n = tr (n*x) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    apply Subtype.ext
    rw [val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tr]
  | succ n ih => rw [_root_.zpow_add, ih, zpow_one, Int.cast_add, Int.cast_one, add_mul, one_mul, tr_add]
  | pred n ih =>
    rw [_root_.zpow_sub, ih, zpow_one, Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg,
      tr_add, show tr (-x) = (tr x)⁻¹ by
        apply Subtype.ext
        rw [val_inv]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [tr,adjugate_fin_two]
        ring]

theorem add_closed {p : ℕ} [Fact p.Prime] (H : Subgroup (S (ZMod p)))
    (f : ZMod p → S (ZMod p)) (add : ∀ x y, f (x+y) = f x * f y)
    {x : ZMod p} (hx : x ≠ 0) (hm : f x ∈ H) (y : ZMod p) : f y ∈ H := by
  have h (n : ℕ) : f (n*x) ∈ H := by
    induction n with
    | zero =>
      have e := add 0 0
      rw [zero_add] at e
      rw [Nat.cast_zero, zero_mul, show f 0 = 1 from mul_left_cancel (e.symm.trans (mul_one _).symm)]
      exact H.one_mem
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add]
      exact H.mul_mem ih hm
  simpa [ZMod.natCast_zmod_val, hx] using h (y/x).val

/-- Multiplying the diagonal on both sides by suitable transvections gives
the two elementary directions. A three-factor elimination then suffices. -/
theorem generated {p : ℕ} [Fact p.Prime] (H : Subgroup (S (ZMod p)))
    {x : ZMod p} (hx : x ≠ 0) (hp : x+1 ≠ 0) (hm : x-1 ≠ 0)
    (ht : (2 : ZMod p) ≠ 0) (hd : diag x hx ∈ H) (hu : tr 2 ∈ H) :
    ∀ g, g ∈ H := by
  have allT := add_closed H tr tr_add ht hu
  have nz : x⁻¹ - x ≠ 0 := by
    intro h
    apply mul_ne_zero hp hm
    have eq := sub_eq_zero.mp h
    have e := mul_inv_cancel₀ hx
    rw [eq] at e
    linear_combination e
  have U : ∀ z, up z ∈ H := by
    apply add_closed H up (by
      intros
      apply Subtype.ext
      rw [val_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [up]
      ring) nz
    have eq : up (x⁻¹-x) = tr (1/(x+1)) * diag x hx * tr (-x/(x+1)) := by
      apply Subtype.ext
      rw [val_mul,val_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [up,diag,tr] <;> field_simp <;> ring
    rw [eq]
    exact H.mul_mem (H.mul_mem (allT _) hd) (allT _)
  have L : ∀ z, lo z ∈ H := by
    apply add_closed H lo (by
      intros
      apply Subtype.ext
      rw [val_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lo]) (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp nz)))
    have eq : lo (x-x⁻¹) = tr (-x/(x+1)) * diag x hx * tr (1/(x+1)) := by
      apply Subtype.ext
      rw [val_mul,val_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lo,diag,tr] <;> field_simp <;> ring
    rw [eq]
    exact H.mul_mem (H.mul_mem (allT _) hd) (allT _)
  have step (g : S (ZMod p)) (hg : g.val 1 0 ≠ 0) : g ∈ H := by
    induction g using Matrix.SpecialLinearGroup.fin_two_induction with
    | h a b c d det =>
      change c ≠ 0 at hg
      have eq : (⟨!![a,b;c,d], by simpa [det_fin_two] using det⟩ : S (ZMod p)) =
          up ((a-1)/c) * lo c * up ((d-1)/c) := by
        apply Subtype.ext
        rw [val_mul,val_mul]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [up,lo] <;> field_simp <;> first | ring1 | linear_combination -det
      rw [eq]
      exact H.mul_mem (H.mul_mem (U _) (L _)) (U _)
  intro g
  by_cases h : g.val 1 0 ≠ 0
  · exact step g h
  have a : g.val 0 0 ≠ 0 := by
    have e := g.property
    rw [det_fin_two,not_ne_iff.mp h, mul_zero, sub_zero] at e
    exact left_ne_zero_of_mul_eq_one e
  have m := step (lo 1 * g) (by rw [val_mul]; simp [lo, Matrix.mul_apply, Fin.sum_univ_two,not_ne_iff.mp h,a])
  exact (H.mul_mem_cancel_left (L 1)).mp m


def torus : Kˣ →* S K where
  toFun u := diag u.val u.ne_zero
  map_one' := by
    apply Subtype.ext
    rw [val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  map_mul' := by
    intros
    apply Subtype.ext
    rw [val_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
    ring

def Split (g : S K) : Prop := ∃ u : Kˣ, IsConj g (torus u)

theorem pair_eq {a b c d : S K} (e : a.val*b.val = c.val*d.val) : a*b=c*d :=
  Subtype.ext e

theorem split_of_disc (g : S K) (h2 : (2:K) ≠ 0) (z : K) (hz : z ≠ 0)
    (hs : g.val.trace ^ 2 - 4 = z^2) : Split g := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d det =>
    rw [trace_fin_two] at hs
    change (a+d)^2 - 4 = z^2 at hs
    by_cases hb : b = 0
    · subst b
      simp only [zero_mul, sub_zero] at det
      have h : a-d ≠ 0 := by
        intro e
        apply pow_ne_zero 2 hz
        linear_combination (a-d)*e - hs + 4*det
      have ha := left_ne_zero_of_mul_eq_one det
      refine ⟨Units.mk0 a ha, IsConj.symm (isConj_iff.mpr ⟨lo (c/(a-d)), ?_⟩)⟩
      apply mul_inv_eq_iff_eq_mul.mpr
      change _ * diag a ha = _
      apply pair_eq
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diag, lo] <;>
        field_simp <;> first | ring1 | linear_combination det | linear_combination -det
    let u := (a+d+z)/2
    let v := (a+d-z)/2
    have uv : u*v=1 := by
      dsimp [u,v]
      field_simp
      linear_combination hs
    have ne : v-u ≠ 0 := by
      dsimp [u,v]
      field_simp
      intro e
      apply hz
      apply mul_left_cancel₀ h2
      linear_combination -e
    have hu := left_ne_zero_of_mul_eq_one uv
    let t := (b*(v-u))⁻¹
    have ht : b*(v-u)*t=1 := mul_inv_cancel₀ (mul_ne_zero hb ne)
    let m : S K := ⟨!![b,b*t;u-a,(v-a)*t], by
      simp [det_fin_two]
      linear_combination ht⟩
    have eu : (u-a)*(u-d)=b*c := by
      dsimp [u]
      field_simp
      linear_combination 4*det - hs
    have ev : (v-a)*(v-d)=b*c := by
      dsimp [v]
      field_simp
      linear_combination 4*det - hs
    refine ⟨Units.mk0 u hu, IsConj.symm (isConj_iff.mpr ⟨m, ?_⟩)⟩
    apply mul_inv_eq_iff_eq_mul.mpr
    change m * diag u hu = _
    apply pair_eq
    have hi : u⁻¹ = v := inv_eq_of_mul_eq_one_right uv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m, diag,hi]
    all_goals first | ring1 | linear_combination eu | linear_combination t*ev

/-- A sequence of primes eventually splitting every fixed quadratic. -/
theorem chooseP (n : ℕ) : ∃ p > n+8, p.Prime ∧ p ≡ 1 [MOD (n+8).factorial] :=
  Nat.forall_exists_prime_gt_and_modEq _ (Nat.factorial_ne_zero _) (Nat.coprime_one_left _)

def P (n : ℕ) := (chooseP n).choose
instance (n : ℕ) : Fact (P n).Prime := ⟨(chooseP n).choose_spec.2.1⟩
theorem large (n : ℕ) : n+8 < P n := (chooseP n).choose_spec.1
theorem congrP (n k : ℕ) (hk : 0 < k) (hle : k ≤ n+8) : P n ≡ 1 [MOD k] :=
  (chooseP n).choose_spec.2.2.of_dvd (Nat.dvd_factorial hk hle)

abbrev F (n : ℕ) := ZMod (P n)

theorem nz_cast {p m : ℕ} (h : 0 < m) (l : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun d => (Nat.le_of_dvd h d).not_gt l

theorem nz_int {p : ℕ} (a : ℤ) (h : a ≠ 0) (l : a.natAbs < p) : (a : ZMod p) ≠ 0 := by
  have e := nz_cast (Int.natAbs_pos.mpr h) l
  intro he
  apply e
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_or_gt 0 a with hpos | hneg
  · rw [abs_of_nonneg hpos,he]
  · rw [abs_of_neg hneg,Int.cast_neg,he,neg_zero]

theorem two (n : ℕ) : (2 : F n) ≠ 0 := by
  simpa using nz_cast (p := P n) (m := 2) (by decide) (by have := large n; omega)

theorem squares (a : ℕ) : ∀ᶠ n in atTop, IsSquare (a : F n) := by
  induction a using Nat.recOnMul with
  | zero => simp
  | one => simp
  | mul a b ha hb =>
    filter_upwards [ha,hb] with n h k
    rw [Nat.cast_mul]
    exact h.mul k
  | prime a ha =>
    filter_upwards [eventually_ge_atTop a] with n hn
    have pn := large n
    have h4 : P n % 4 = 1 := congrP n 4 (by decide) (by omega)
    rw [← legendreSym.eq_one_iff' (P n) (nz_cast ha.pos (by omega))]
    by_cases h : a = 2
    · subst a
      have h8 : P n % 8 = 1 := congrP n 8 (by decide) (by omega)
      have even : P n % 2 ≠ 0 := by omega
      rw [Nat.cast_ofNat,legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
        if_neg even, if_pos (Or.inl h8)]
    let : Fact a.Prime := ⟨ha⟩
    rw [← legendreSym.quadratic_reciprocity_one_mod_four h4 h,legendreSym.mod]
    have he : P n % a = 1 := Eq.trans (congrP n a ha.pos (by omega) : P n % a = 1 % a)
      (Nat.mod_eq_of_lt ha.one_lt)
    rw [← Int.natCast_emod, he, Nat.cast_one,legendreSym.at_one]

theorem int_squares (a : ℤ) (ha : a ≠ 0) :
    ∀ᶠ n in atTop, ∃ z : F n, z ≠ 0 ∧ (a : F n) = z^2 := by
  filter_upwards [squares a.natAbs, eventually_ge_atTop a.natAbs] with n h hn
  have ne := nz_int (p:=P n) a ha (by have := large n; omega)
  have sq : IsSquare (a : F n) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs] at h
    rcases le_or_gt 0 a with pos | neg
    · simpa [abs_of_nonneg pos] using h
    · have m : IsSquare (-1 : F n) := ZMod.exists_sq_eq_neg_one_iff.mpr
        (by have : P n % 4 = 1 := congrP n 4 (by decide) (by omega); omega)
      simpa [abs_of_neg neg] using m.mul h
  obtain ⟨z,hz⟩ := sq
  exact ⟨z,fun h => ne (by simp [hz,h]),by rw [hz,pow_two]⟩

abbrev Block := ℤ × ℤ

def evalB {G : Type} [Group G] (D T : G) (b : Block) := D^b.1 * T^b.2
def word {G : Type} [Group G] (D T : G) (l : List Block) := (l.map (evalB D T)).prod

def numer (q : ℕ) (b : Block) : Mat ℤ :=
  !![((q:ℤ)^b.1.toNat)^2,0;0,((q:ℤ)^(-b.1).toNat)^2] *
    !![1+b.2*2,b.2*2;-(b.2*2),1-b.2*2]

def reduceM (p : ℕ) : Mat ℤ →+* Mat (ZMod p) := (Int.castRingHom (ZMod p)).mapMatrix

theorem red_apply (p : ℕ) (M : Mat ℤ) (i j : Fin 2) : reduceM p M i j = (M i j : ZMod p) := rfl

theorem scaled {p q : ℕ} [Fact p.Prime] (h : (q:ZMod p) ≠ 0) (b : Block) :
    ∃ s : ZMod p, s ≠ 0 ∧ reduceM p (numer q b) =
      s • (evalB (diag (q:ZMod p) h) (tr 2) b).val := by
  refine ⟨(q:ZMod p)^b.1.natAbs, pow_ne_zero _ h, ?_⟩
  have hd : diag (q:ZMod p) h ^ b.1 = torus ((Units.mk0 (q:ZMod p) h)^b.1) :=
    (map_zpow torus (Units.mk0 (q:ZMod p) h) b.1).symm
  rw [evalB, hd, tr_int, val_mul]
  have tv (u : (ZMod p)ˣ) : (torus u).val = !![u.val,0;0,u.val⁻¹] := rfl
  rw [tv, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  obtain ⟨i,j⟩ := b
  cases i <;> ext a c <;> fin_cases a <;> fin_cases c <;>
    simp [red_apply, numer, tr, zpow_negSucc] <;> field_simp

theorem scaled_list {p q : ℕ} [Fact p.Prime] (h : (q:ZMod p) ≠ 0) (l : List Block) :
    ∃ s : ZMod p, s ≠ 0 ∧ reduceM p (l.map (numer q)).prod =
      s • (word (diag (q:ZMod p) h) (tr 2) l).val := by
  induction l with
  | nil => exact ⟨1,one_ne_zero,by simp [word]⟩
  | cons b l ih =>
    obtain ⟨s,hs,es⟩ := scaled h b
    obtain ⟨t,ht,et⟩ := ih
    refine ⟨s*t,mul_ne_zero hs ht,?_⟩
    rw [List.map_cons,List.prod_cons,map_mul,es,et, Matrix.smul_mul, Matrix.mul_smul,smul_smul]
    simp only [word,List.map_cons,List.prod_cons,val_mul]

/-- Reduction at the auxiliary prime leaves one full row and one zero row. -/
def Row (M : Mat K) :=
  (M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0) ∨
  (M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0)

theorem Row.mul {M N : Mat K} (h : Row M) (k : Row N) : Row (M*N) := by
  rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;>
    rcases k with ⟨e,f,g,h⟩ | ⟨e,f,g,h⟩ <;>
    simp [Row, Matrix.mul_apply, Fin.sum_univ_two,a,b,c,d,e,f,g,h]

theorem row_block {q : ℕ} [Fact q.Prime] {b : Block} (i : b.1 ≠ 0) (j : b.2 ≠ 0)
    (small : 2*b.2.natAbs+1 < q) : Row (reduceM q (numer q b)) := by
  have a := nz_int (p:=q) (1+b.2*2) (by omega) (by omega)
  have c := nz_int (p:=q) (b.2*2) (by omega) (by omega)
  have d := nz_int (p:=q) (1-b.2*2) (by omega) (by omega)
  push_cast at a c d
  rcases lt_or_gt_of_ne i with neg | pos
  · have hn : (-b.1).toNat ≠ 0 := by omega
    left
    simp [red_apply,numer,Int.toNat_of_nonpos neg.le,hn,a,c]
  · have hn : b.1.toNat ≠ 0 := by omega
    right
    simp [red_apply,numer,Int.toNat_of_nonpos (neg_nonpos.mpr pos.le),hn,c,d]

def disc (M : Mat ℤ) := M.trace^2 - 4*M.det

theorem red_disc (p : ℕ) (M : Mat ℤ) :
    (disc M : ZMod p) = (reduceM p M).trace^2 - 4 * (reduceM p M).det := by
  simp [disc,trace_fin_two,det_fin_two, red_apply]

theorem disc_ne {q : ℕ} [Fact q.Prime] {M : Mat ℤ} (h : Row (reduceM q M)) : disc M ≠ 0 := by
  intro e
  have k := red_disc q M
  rw [e,Int.cast_zero] at k
  rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;>
    simp [trace_fin_two,det_fin_two,a,b,c,d] at k
  · exact pow_ne_zero 2 a k.symm
  · exact pow_ne_zero 2 d k.symm

theorem row_list {q : ℕ} [Fact q.Prime] (l : List Block) (ne : l ≠ [])
    (ok : ∀ b ∈ l, b.1 ≠ 0 ∧ b.2 ≠ 0 ∧ 2*b.2.natAbs+1 < q) :
    Row (reduceM q (l.map (numer q)).prod) := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨i,j,s⟩ := ok b (by simp)
    have h := row_block i j s
    by_cases empty : l = []
    · simpa [empty] using h
    rw [List.map_cons,List.prod_cons,map_mul]
    exact h.mul (ih empty fun x hx => ok x (by simp [hx]))

def Good (q : ℕ) (l : List Block) :=
  ∀ᶠ n in atTop, ∀ h : (q : F n) ≠ 0, Split (word (diag (q : F n) h) (tr 2) l)

theorem good_regular {q : ℕ} [Fact q.Prime] (l : List Block) (ne : l ≠ [])
    (ok : ∀ b ∈ l, b.1 ≠ 0 ∧ b.2 ≠ 0 ∧ 2*b.2.natAbs+1 < q) : Good q l := by
  have hd := disc_ne (row_list l ne ok)
  filter_upwards [int_squares _ hd] with n hn
  intro h
  obtain ⟨z,hz,e⟩ := hn
  obtain ⟨s,hs,m⟩ := scaled_list h l
  apply split_of_disc _ (two n) (z/s) (div_ne_zero hz hs)
  rw [red_disc, m, trace_smul, det_smul_of_tower] at e
  simp only [Fintype.card_fin, smul_eq_mul, Matrix.SpecialLinearGroup.det_coe, mul_one] at e
  field_simp
  linear_combination e

theorem good_rotate {q : ℕ} {l k : List Block} (h : Good q (k++l)) : Good q (l++k) := by
  filter_upwards [h] with n hn
  intro hx
  obtain ⟨u,e⟩ := hn hx
  refine ⟨u,IsConj.trans ?_ e⟩
  simp only [word,List.map_append,List.prod_append]
  exact isConj_iff.mpr ⟨(word (diag (q:F n) hx) (tr 2) l)⁻¹,by
    simp [word,← mul_assoc]⟩

/-- The total absolute transvection exponent controls reduction modulo q. -/
def cost (l : List Block) := (l.map fun b => b.2.natAbs).sum
/-- The diagonal exponent left after subtracting the twist of each transvection. -/
def drift (r : ℕ) (l : List Block) := (l.map fun b => b.1 - ((r:ℤ)+1)*b.2).sum

def Short (r : ℕ) (l : List Block) := cost l ≤ r ∧ (drift r l).natAbs ≤ r

theorem short_rotate {r : ℕ} {l k : List Block} (h : Short r (l++k)) : Short r (k++l) := by
  simp only [Short,cost,drift,List.map_append,List.sum_append] at *
  rwa [add_comm,add_comm (List.sum (_ : List ℤ))]

theorem short_merge {r : ℕ} {l : List Block} {a b : Block} (h : Short r (a::b::l)) :
    Short r ((a+b)::l) := by
  simp only [Short,cost,drift,List.map_cons,List.sum_cons,Prod.fst_add,Prod.snd_add] at *
  rw [mul_add]
  have := Int.natAbs_add_le a.2 b.2
  omega

theorem cost_bound {b : Block} {l : List Block} (h : b ∈ l) : b.2.natAbs ≤ cost l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [cost,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hm
    · omega
    · exact le_trans (ih hm) (Nat.le_add_left _ _)

theorem merge_good {q : ℕ} {a b : Block} {l : List Block} (zero : a.2 = 0 ∨ b.1 = 0)
    (h : Good q ((a+b)::l)) : Good q (a::b::l) := by
  filter_upwards [h] with n hn
  intro hx
  have hh := hn hx
  simp only [word,List.map_cons,List.prod_cons,evalB,Prod.fst_add,Prod.snd_add,
    _root_.zpow_add] at hh ⊢
  rcases zero with z|z <;> simpa only [z,zpow_zero,mul_one,one_mul,mul_assoc] using hh

/-- Rotate any block with a zero exponent to a boundary and merge it
with its neighbor. A lone pure transvection must be trivial since the
absolute drift of a nonzero one is at least r+1. -/
theorem short_good {q r : ℕ} [Fact q.Prime] (bound : 2*r+1 < q)
    (l : List Block) (short : Short r l) : Good q l := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases emp : l = []
    · subst l
      filter_upwards with n
      intro hx
      exact ⟨1,by simp [word]⟩
    by_cases reg : ∀ b ∈ l, b.1 ≠ 0 ∧ b.2 ≠ 0
    · apply good_regular l emp
      intro b h
      have k := (cost_bound h).trans short.1
      exact ⟨(reg b h).1,(reg b h).2,by omega⟩
    push Not at reg
    obtain ⟨b,hb,hz⟩ := reg
    obtain ⟨u,v,rfl⟩ := List.append_of_mem hb
    have rot := short_rotate short
    rw [List.cons_append] at rot
    apply good_rotate
    rw [List.cons_append]
    generalize e : v++u = t at rot ⊢
    have len : (u++b::v).length = t.length+1 := by simp [← e]; omega
    by_cases empty : t = []
    · rw [empty] at rot ⊢
      have z : b.2 = 0 := by
        by_cases i : b.1 = 0
        · have h := rot.2
          simp [drift,i,Int.natAbs_mul] at h
          rw [show ((r:ℤ)+1).natAbs = r+1 by omega] at h
          by_contra ne
          have := Nat.mul_le_mul_left (r+1) (Int.natAbs_pos.mpr ne)
          omega
        exact hz i
      filter_upwards with n
      intro hx
      refine ⟨(Units.mk0 (q:F n) hx)^b.1,?_⟩
      rw [map_zpow]
      simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        evalB,z,zpow_zero]
      exact IsConj.refl _
    by_cases j : b.2 = 0
    · obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil empty
      apply merge_good (Or.inl j)
      apply ih _ _ _ (short_merge rot) rfl
      rw [← hn,len]
      simp
    have i : b.1 = 0 := Classical.byContradiction fun hi => j (hz hi)
    have ex : ∃ w a, t = w ++ [a] :=
      ⟨_,_,(List.dropLast_append_getLast empty).symm⟩
    obtain ⟨w,a,rfl⟩ := ex
    rw [← List.cons_append]
    apply good_rotate
    rw [List.singleton_append]
    apply merge_good (Or.inr i)
    rw [← List.cons_append] at rot
    have rot' := short_rotate rot
    rw [List.singleton_append] at rot'
    apply ih _ _ _ (short_merge rot') rfl
    rw [← hn,len]
    simp

def marks {G : Type} [Group G] (r : ℕ) (D T : G) (i : Fin 2) : G :=
  if i = 0 then D else D^(r+1)*T

def encode (r : ℕ) (x : Fin 2 × Bool) : List Block :=
  if x.1 = 0 then [(if x.2 then 1 else -1,0)]
  else if x.2 then [((r:ℤ)+1,1)] else [(0,-1),(-((r:ℤ)+1),0)]

theorem encoding {G : Type} [Group G] (r : ℕ) (D T : G) (w : List (Fin 2 × Bool)) :
    FreeGroup.lift (marks r D T) (FreeGroup.mk w) = word D T (w.flatMap (encode r)) := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => simp [word]
  | cons x w ih =>
    rw [List.map_cons,List.prod_cons,ih,List.flatMap_cons]
    obtain ⟨i,b⟩ := x
    fin_cases i <;> cases b <;> simp [word,encode,evalB,marks,mul_assoc, pow_succ,
      _root_.zpow_add]

theorem encoded_short (r : ℕ) (w : List (Fin 2 × Bool)) (hw : w.length ≤ r) :
    Short r (w.flatMap (encode r)) := by
  suffices cost (w.flatMap (encode r)) ≤ w.length ∧
      (drift r (w.flatMap (encode r))).natAbs ≤ w.length from
    ⟨this.1.trans hw,this.2.trans hw⟩
  clear hw
  induction w with
  | nil => simp [cost,drift]
  | cons x w ih =>
    obtain ⟨i,b⟩ := x
    simp only [cost,drift] at ih
    fin_cases i <;> cases b <;>
      simp [cost,drift,encode] <;> omega

theorem models (r : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (e : Fin 2 → S (ZMod p)),
      Function.Surjective (FreeGroup.lift e) ∧
      ∀ w : List (Fin 2 × Bool), w.length ≤ r → Split (FreeGroup.lift e (FreeGroup.mk w)) := by
  obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (2*r+2)
  let : Fact q.Prime := ⟨pr⟩
  let W := Σ m : Fin (r+1), Fin m.val → Fin 2 × Bool
  have all : ∀ᶠ n in atTop, ∀ w : W, ∀ h : (q : F n) ≠ 0,
      Split (word (diag (q : F n) h) (tr 2) ((List.ofFn w.2).flatMap (encode r))) := by
    apply eventually_all.mpr
    intro w
    exact short_good (by omega : 2*r+1 < q) _ (encoded_short r _ (by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ w.1.isLt))
  obtain ⟨n,hn,hall⟩ := ((eventually_ge_atTop q).and all).exists
  have pn := large n
  have hx := nz_cast pr.pos (show q < P n by omega)
  have hp : (q : F n)+1 ≠ 0 := by
    simpa using nz_cast (p:=P n) (m:=q+1) (by omega) (by omega)
  have hm : (q : F n)-1 ≠ 0 := by
    simpa [Nat.cast_sub (show 1 ≤ q by omega)] using
      nz_cast (p:=P n) (m:=q-1) (by omega) (by omega)
  let D := diag (q : F n) hx
  let T : S (F n) := tr 2
  let e := marks r D T
  refine ⟨P n,inferInstance,e,?_,?_⟩
  · let H := (FreeGroup.lift e).range
    have he (i : Fin 2) : e i ∈ H := ⟨FreeGroup.of i,by simp⟩
    have d : D ∈ H := he 0
    have b : D^(r+1)*T ∈ H := he 1
    have t := (H.mul_mem_cancel_left (H.pow_mem d (r+1))).mp b
    exact generated H hx hp hm (two n) d t
  · intro w hw
    rw [encoding]
    simpa only [List.ofFn_get] using hall ⟨⟨w.length,by omega⟩,w.get⟩ hx

end
end LocalBalls

open LocalBalls in
theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8b_R1.H1 := by
  intro r
  obtain ⟨p,pr,e,sur,hs⟩ := models r
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α:=(ZMod p)ˣ)
  obtain ⟨a,ha⟩ := sur (torus u)
  refine ⟨2,S (ZMod p),inferInstance,e,a,sur,?_,?_⟩
  · refine ⟨up 1,lo 1,?_⟩
    intro eq
    have h := congrArg (fun g : S (ZMod p) => g.val 0 0) eq
    change ((up (1:ZMod p)).val * (lo (1:ZMod p)).val : Mat (ZMod p)) 0 0 =
      ((lo (1:ZMod p)).val * (up (1:ZMod p)).val : Mat (ZMod p)) 0 0 at h
    simp [up,lo,Matrix.mul_apply,Fin.sum_univ_two] at h
  · intro w hw
    obtain ⟨v,hv⟩ := hs w hw
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (hu v)
    exact ⟨k,by rw [ha,←map_zpow,hk]; exact hv⟩
