import OMAStatements.S_oeis_a030063

/-!
# OEIS A030063: a reduction to two divisor problems
Credit: @craigcode

If a quintuple exists, take one whose largest entry e is as small as possible.
For each of its three smaller entries a,b,c, move the corresponding Pell
solution for the pair with d backwards, two steps at a time, until its second
coordinate lands in (-d,d). Each double step preserves the residue modulo 2d.
The three representatives agree. Unless it is ±1 it yields a smaller common
extension, contradicting the choice of e. The three other centered
coordinates are +1.

Thus e = 4N, and N admits representations i(ai+1), j(bj+1), k(ck+1),
and l(dl+ε) with ε = ±1 and l < k < j < i. Each entry of the quadruple is
recovered from N and its index by integer division. A kernel-checked
enumeration excludes N ≤ 10000. H1 (ε = +1) and H2 (ε = −1) cover every
N > 10000.

Status: H1 and H2 are not weaker than the original theorem. Any counterexample
to either gives the Diophantine quintuple {a,b,c,d,4N}, so together with the
enumeration they are equivalent to it. Both follow from He, Togbé and
Ziegler, "There is no Diophantine quintuple", Trans. Amer. Math. Soc. 371
(2019), 6665–6709. They are not open, only not yet formalized.
-/

namespace OMA.R_oeis_a030063_R3

/-- Case ε = +1: no quadruple a < b < c < d recovered from N > 10000 and indices
l < k < j < i via N = i(ai+1) = j(bj+1) = k(ck+1) = l(dl+1) is Diophantine,
i.e. c*d+1 is not a square when the other five pair products plus one are. -/
def H1 : Prop :=
  ∀ N i j k l : ℤ, 10000 < N → 0 < l → l < k → k < j → j < i → i*(i+1) ≤ N →
    i^2 ∣ N-i → j^2 ∣ N-j → k^2 ∣ N-k → l^2 ∣ N-l →
    let a := (N-i)/i^2
    let b := (N-j)/j^2
    let c := (N-k)/k^2
    let d := (N-l)/l^2
    0 < a → a < b → b < c → c < d →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (b*c+1) →
    IsSquare (a*d+1) → IsSquare (b*d+1) → ¬ IsSquare (c*d+1)


/-- Case ε = −1: as `H1`, but with N = l(dl−1), so d = (N+l)/l^2. -/
def H2 : Prop :=
  ∀ N i j k l : ℤ, 10000 < N → 0 < l → l < k → k < j → j < i → i*(i+1) ≤ N →
    i^2 ∣ N-i → j^2 ∣ N-j → k^2 ∣ N-k → l^2 ∣ N+l →
    let a := (N-i)/i^2
    let b := (N-j)/j^2
    let c := (N-k)/k^2
    let d := (N+l)/l^2
    0 < a → a < b → b < c → c < d →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (b*c+1) →
    IsSquare (a*d+1) → IsSquare (b*d+1) → ¬ IsSquare (c*d+1)


/-- A hypothetical quintuple can be chosen with its largest member as small as possible. -/
lemma choose_minimum (hc : ∃ s, OMA.S_oeis_a030063.IsDiophantineFiveTuple s) :
    ∃ a b c d e : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      OMA.S_oeis_a030063.IsDiophantineFiveTuple {a,b,c,d,e} ∧
      ∀ t, OMA.S_oeis_a030063.IsDiophantineFiveTuple t → e ≤ t.sup id := by
  classical
  have hex : ∃ n, ∃ s, OMA.S_oeis_a030063.IsDiophantineFiveTuple s ∧ s.sup id = n := by
    obtain ⟨s, hs⟩ := hc
    exact ⟨_,s,hs,rfl⟩
  obtain ⟨s, hs, hmax⟩ := Nat.find_spec hex
  let f := s.orderEmbOfFin hs.1
  have mem (i : Fin 5) : f i ∈ s := s.orderEmbOfFin_mem hs.1 i
  have ord (i j : Fin 5) (h : i < j) : f i < f j := f.strictMono h
  have h01 := ord 0 1 (by decide)
  have h12 := ord 1 2 (by decide)
  have h23 := ord 2 3 (by decide)
  have h34 := ord 3 4 (by decide)
  let t : Finset ℕ := {f 0,f 1,f 2,f 3,f 4}
  have sub : t ⊆ s := by simp [t, Finset.insert_subset_iff, mem]
  have card : t.card = 5 := by
    have ne (i j : Fin 5) (h : i < j) : f i ≠ f j := (ord i j h).ne
    simp [t, ne 0 1 (by decide), ne 0 2 (by decide), ne 0 3 (by decide),
      ne 0 4 (by decide), ne 1 2 (by decide), ne 1 3 (by decide),
      ne 1 4 (by decide), ne 2 3 (by decide), ne 2 4 (by decide), ne 3 4 (by decide)]
  have eq : t = s := Finset.eq_of_subset_of_card_le sub (by rw [card,hs.1])
  have valid : OMA.S_oeis_a030063.IsDiophantineFiveTuple t := eq.symm ▸ hs
  refine ⟨_,_,_,_,_,hs.2.1 _ (mem 0),h01,h12,h23,h34,valid,?_⟩
  intro v hv
  have hle : f 4 ≤ s.sup id := Finset.le_sup (f := id) (mem 4)
  rw [hmax] at hle
  exact hle.trans (Nat.find_min' hex ⟨v,hv,rfl⟩)

lemma not_self_square {n : ℕ} (hn : 0 < n) : ¬ IsSquare (n*n+1) := by
  rintro ⟨x,hx⟩
  have hnx : n < x := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h
    omega
  have := Nat.mul_self_le_mul_self (show n+1 ≤ x by omega)
  nlinarith

/-- A positive common extension below d would replace e and contradict minimality. -/
lemma minimum_nat {a b c d e : ℕ} (ab : a < b) (bc : b < c) (cd : c < d)
    (de : d < e) (hfive : OMA.S_oeis_a030063.IsDiophantineFiveTuple {a,b,c,d,e})
    (hleast : ∀ t, OMA.S_oeis_a030063.IsDiophantineFiveTuple t → e ≤ t.sup id) {v : ℕ} (hv : v < d)
    (ha : IsSquare (a*v+1)) (hb : IsSquare (b*v+1))
    (hc : IsSquare (c*v+1)) (hd : IsSquare (d*v+1)) : v = 0 := by
  by_contra hv0
  have hpos : 0 < v := Nat.pos_of_ne_zero hv0
  let t : Finset ℕ := {a,b,c,d}
  have hsq (x) (hx : x ∈ t) : IsSquare (x*v+1) := by
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have vout : v ∉ t := fun hx => not_self_square hpos (hsq v hx)
  have sub : t ⊆ ({a,b,c,d,e} : Finset ℕ) := by
    intro x hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have four : t.card = 4 := by
    simp [t, ab.ne, (ab.trans bc).ne, ((ab.trans bc).trans cd).ne,
      bc.ne, (bc.trans cd).ne, cd.ne]
  have five : OMA.S_oeis_a030063.IsDiophantineFiveTuple (insert v t) := by
    refine ⟨by simp [vout,four], ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact hpos
      · exact hfive.2.1 x (sub h)
    · intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with hxv|hxt
      · rcases Finset.mem_insert.mp hy with hyv|hyt
        · exact (hne (hxv.trans hyv.symm)).elim
        · simpa [hxv, mul_comm] using hsq y hyt
      · rcases Finset.mem_insert.mp hy with hyv|hyt
        · simpa [hyv] using hsq x hxt
        · exact hfive.2.2 _ (sub hxt) _ (sub hyt) hne
  have small : (insert v t).sup id ≤ d := by
    apply Finset.sup_le
    intro x hx
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  exact (not_le_of_gt de) ((hleast _ five).trans small)

lemma root_isSquare {z x : ℤ} (hx : x^2 = z) : IsSquare z :=
  ⟨x, by simpa [pow_two] using hx.symm⟩

lemma pos_root {a b : ℕ} (hs : IsSquare (a*b+1)) :
    ∃ x : ℤ, 0 < x ∧ x^2 = (a : ℤ)*b+1 := by
  obtain ⟨x, hx⟩ := hs
  have hpos : 0 < x := by
    by_contra! h
    have hz : x = 0 := by omega
    simp [hz] at hx
  exact ⟨x, by exact_mod_cast hpos, by exact_mod_cast (by simpa [pow_two] using hx.symm : x^2 = a*b+1)⟩

lemma minimal_witnesses (h : ∃ s, OMA.S_oeis_a030063.IsDiophantineFiveTuple s) :
    ∃ a b c d e r s t x y z X Y Z W : ℤ,
      0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      0 < r ∧ 0 < s ∧ 0 < t ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      0 < X ∧ 0 < Y ∧ 0 < Z ∧ 0 < W ∧
      r^2 = a*b+1 ∧ s^2 = a*c+1 ∧ t^2 = b*c+1 ∧
      x^2 = a*d+1 ∧ y^2 = b*d+1 ∧ z^2 = c*d+1 ∧
      X^2 = a*e+1 ∧ Y^2 = b*e+1 ∧ Z^2 = c*e+1 ∧ W^2 = d*e+1 ∧
      ∀ v : ℤ, 0 < v → v < d → (∃ A : ℤ, A^2=a*v+1) →
        (∃ B : ℤ, B^2=b*v+1) → (∃ C : ℤ, C^2=c*v+1) →
        (∃ D : ℤ, D^2=d*v+1) → False := by
  obtain ⟨a,b,c,d,e,ha,hab,hbc,hcd,hde,hfive,hleast⟩ := choose_minimum h
  have pair (i j : ℕ) (hi : i ∈ ({a,b,c,d,e} : Finset ℕ))
      (hj : j ∈ ({a,b,c,d,e} : Finset ℕ)) (hij : i < j) :=
    pos_root (hfive.2.2 i hi j hj hij.ne)
  obtain ⟨r,hr,hr₂⟩ := pair a b (by simp) (by simp) (by omega)
  obtain ⟨s,hs,hs₂⟩ := pair a c (by simp) (by simp) (by omega)
  obtain ⟨t,ht,ht₂⟩ := pair b c (by simp) (by simp) (by omega)
  obtain ⟨x,hx,hx₂⟩ := pair a d (by simp) (by simp) (by omega)
  obtain ⟨y,hy,hy₂⟩ := pair b d (by simp) (by simp) (by omega)
  obtain ⟨z,hz,hz₂⟩ := pair c d (by simp) (by simp) (by omega)
  obtain ⟨X,hX,hX₂⟩ := pair a e (by simp) (by simp) (by omega)
  obtain ⟨Y,hY,hY₂⟩ := pair b e (by simp) (by simp) (by omega)
  obtain ⟨Z,hZ,hZ₂⟩ := pair c e (by simp) (by simp) (by omega)
  obtain ⟨W,hW,hW₂⟩ := pair d e (by simp) (by simp) (by omega)
  refine ⟨a,b,c,d,e,r,s,t,x,y,z,X,Y,Z,W, by exact_mod_cast ha,
    by exact_mod_cast hab, by exact_mod_cast hbc, by exact_mod_cast hcd, by exact_mod_cast hde,
    hr,hs,ht,hx,hy,hz,hX,hY,hZ,hW,hr₂,hs₂,ht₂,hx₂,hy₂,hz₂,hX₂,hY₂,hZ₂,hW₂,?_⟩
  intro v hv hvd hA hB hC hD
  have cast (k : ℕ) (hk : ∃ f : ℤ, f^2 = k*v+1) : IsSquare (k*v.toNat+1) := by
    obtain ⟨f,hf⟩ := hk
    apply Int.isSquare_natCast_iff.mp
    simpa [Int.toNat_of_nonneg hv.le] using root_isSquare hf
  have hn := minimum_nat hab hbc hcd hde hfive hleast (v := v.toNat)
    (by omega) (cast a hA) (cast b hB) (cast c hC) (cast d hD)
  omega

/-- The double inverse step has positive first coordinate and brings any W ≥ d
strictly down, without passing −d. -/
lemma inverse_bounds {a d r X W : ℤ} (ha : 0 < a) (had : a < d) (hr : 0 < r)
    (hroot : r^2 = a*d+1) (hX : 0 < X) (hW : d ≤ W)
    (hN : a*W^2 - d*X^2 = a-d) :
    0 < (2*a*d+1)*X-2*a*r*W ∧
      -d < (2*a*d+1)*W-2*d*r*X ∧ (2*a*d+1)*W-2*d*r*X < W := by
  have hd := ha.trans had
  have hW₀ := hd.trans_le hW
  have hR : 0 < a*d+1 := by positivity
  have h₁ : ((2*a*d+1)*X)^2 - (2*a*r*W)^2 =
      X^2+4*a*(a*d+1)*(d-a) := by
    linear_combination -4*a^2*W^2*hroot - 4*a*(a*d+1)*hN
  have h₂ : ((2*a*d+1)*W+d)^2 - (2*d*r*X)^2 =
      (W+d)^2+4*a*d^2*W-4*d*(a*d+1)*(d-a) := by
    linear_combination -4*d^2*X^2*hroot + 4*d*(a*d+1)*hN
  have h₃ : (r*X)^2-(a*W)^2 = X^2+a*(d-a) := by
    linear_combination X^2*hroot-a*hN
  have h₁p : 0 < X^2+4*a*(a*d+1)*(d-a) := by
    have h := sub_pos.mpr had
    positivity
  have h₂p : 0 < (W+d)^2+4*a*d^2*W-4*d*(a*d+1)*(d-a) := by
    have hs := mul_self_le_mul_self (show 0 ≤ 2*d by omega) (show 2*d ≤ W+d by omega)
    have hm := mul_le_mul_of_nonneg_left hW (show 0 ≤ 4*a*d^2 by positivity)
    nlinarith only [hs,hm,mul_pos (show 0 < 4*a*d by positivity) hR]
  have h₃p : 0 < X^2+a*(d-a) := by
    have h := sub_pos.mpr had
    positivity
  have aux {s t : ℤ} (hs : 0 ≤ s) (h : 0 < s^2-t^2) : t < s := by
    by_contra! hn
    nlinarith only [h,mul_self_le_mul_self hs hn]
  have hi := aux (show 0 ≤ (2*a*d+1)*X by positivity) (h₁ ▸ h₁p)
  have hj := aux (show 0 ≤ (2*a*d+1)*W+d by positivity) (h₂ ▸ h₂p)
  have hk := aux (show 0 ≤ r*X by positivity) (h₃ ▸ h₃p)
  exact ⟨by omega,by omega,by nlinarith only [mul_lt_mul_of_pos_left hk hd]⟩


lemma centered_seed {a d r : ℤ} (ha : 0 < a) (had : a < d) (hr : 0 < r)
    (hroot : r^2 = a*d+1) (X W : ℤ) (hX : 0 < X) (hw : -d < W)
    (hN : a*W^2 - d*X^2 = a-d) :
    ∃ u v : ℤ, 0 < u ∧ -d < v ∧ v < d ∧
      a*v^2-d*u^2 = a-d ∧ v ≡ W [ZMOD 2*d] ∧ u ≡ X [ZMOD 2*a] := by
  by_cases hv : W < d
  · exact ⟨X,W,hX,hw,hv,hN,Int.ModEq.refl _,Int.ModEq.refl _⟩
  · have hW : d ≤ W := le_of_not_gt hv
    let U := (2*a*d+1)*X-2*a*r*W
    let V := (2*a*d+1)*W-2*d*r*X
    obtain ⟨hU,hV,hlt⟩ := inverse_bounds ha had hr hroot hX hW hN
    have hNV : a*V^2-d*U^2 = a-d := by
      dsimp [U,V]
      linear_combination 4*a*d*(d*X^2-a*W^2)*hroot + hN
    obtain ⟨u,v,hu,hv₁,hv₂,hn,hvw,hux⟩ := centered_seed ha had hr hroot U V hU hV hNV
    have hcV : V ≡ W [ZMOD 2*d] := Int.modEq_iff_dvd.mpr ⟨r*X-a*W,by dsimp [V]; ring⟩
    have hcU : U ≡ X [ZMOD 2*a] := Int.modEq_iff_dvd.mpr ⟨r*W-d*X,by dsimp [U]; ring⟩
    exact ⟨u,v,hu,hv₁,hv₂,hn,hvw.trans hcV,hux.trans hcU⟩
termination_by W.toNat
decreasing_by
  dsimp [V] at *
  omega

lemma equal_centered {d u v : ℤ} (hu : -d < u) (hu' : u < d)
    (hv : -d < v) (hv' : v < d) (he : u ≡ v [ZMOD 2*d]) : u = v := by
  obtain ⟨k,hk⟩ := he.dvd
  rcases lt_trichotomy k 0 with hn|rfl|hp
  · have hh := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ 2*d by omega)
    linarith only [hk,hh,hv,hu']
  · simp at hk
    omega
  · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ 2*d by omega)
    linarith only [hk,hh,hu,hv']

lemma common_extension {d W v e : ℤ} (hd : 1 < d) (hW : W^2 = d*e+1)
    (hv : -d < v) (hv' : v < d) (hc : v ≡ W [ZMOD 2*d]) :
    ∃ t : ℤ, 0 ≤ t ∧ t < d ∧ v^2 = d*t+1 := by
  obtain ⟨k,hk⟩ := hc.dvd
  let t := e-2*k*(W+v)
  have he : v^2 = d*t+1 := by
    dsimp [t]
    linear_combination hW-(W+v)*hk
  have h₀ : 0 ≤ t := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (show 0 ≤ d by omega)
    nlinarith only [hh,sq_nonneg v,hd,he]
  have h₁ : t < d := by
    by_contra! hn
    nlinarith only [he,mul_le_mul_of_nonneg_left hn (show 0 ≤ d by omega),
      mul_pos (show 0 < d-v by omega) (show 0 < d+v by omega)]
  exact ⟨t,h₀,h₁,he⟩

lemma shared_roots {a d v u t : ℤ} (hd : 0 < d)
    (hv : v^2 = d*t+1) (hn : a*v^2-d*u^2 = a-d) : u^2 = a*t+1 := by
  apply mul_left_cancel₀ (a := d) (by omega)
  linear_combination a*hv-hn

lemma quadratic_parameter {a e X ε : ℤ} (ha : 0 < a) (he : 0 < e)
    (hX : 0 < X) (hX₂ : X^2 = a*e+1) (hε : ε=1 ∨ ε= -1)
    (hc : ε ≡ X [ZMOD 2*a]) : ∃ i : ℤ, 0 < i ∧ e=4*i*(a*i+ε) := by
  obtain ⟨i,hi⟩ := hc.dvd
  have hX₁ : 1 < X := by
    by_contra! hh
    have hsq := mul_self_le_mul_self hX.le hh
    nlinarith only [hX₂,mul_pos ha he,hsq]
  have hε₁ : ε ≤ 1 := by rcases hε with rfl|rfl <;> omega
  have hipos : 0 < i := pos_of_mul_pos_right (a := 2*a) (by rw [← hi]; omega) (by omega)
  have hε₂ : ε^2 = 1 := by rcases hε with rfl|rfl <;> norm_num
  refine ⟨i,hipos,?_⟩
  apply mul_left_cancel₀ (a := a) (by omega)
  linear_combination (X+ε+2*a*i)*hi-hX₂+hε₂

/-- Minimality forces three positive residues and a common sign at the fourth entry. -/
lemma minimal_parameters {a b c d e x y z X Y Z W : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W)
    (hx₂ : x^2 = a*d+1) (hy₂ : y^2 = b*d+1) (hz₂ : z^2 = c*d+1)
    (hX₂ : X^2 = a*e+1) (hY₂ : Y^2 = b*e+1)
    (hZ₂ : Z^2 = c*e+1) (hW₂ : W^2 = d*e+1)
    (hmin : ∀ t : ℤ, 0 < t → t < d → (∃ A : ℤ, A^2=a*t+1) →
      (∃ B : ℤ, B^2=b*t+1) → (∃ C : ℤ, C^2=c*t+1) → (∃ D : ℤ, D^2=d*t+1) → False) :
    ∃ i j k l : ℤ, 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧ ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      e=4*i*(a*i+1) ∧ e=4*j*(b*j+1) ∧ e=4*k*(c*k+1) ∧ e=4*l*(d*l+ε) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  have hNa : a*W^2-d*X^2 = a-d := by linear_combination a*hW₂-d*hX₂
  have hNb : b*W^2-d*Y^2 = b-d := by linear_combination b*hW₂-d*hY₂
  have hNc : c*W^2-d*Z^2 = c-d := by linear_combination c*hW₂-d*hZ₂
  obtain ⟨A,v,hA,hva,hva',hNA,hvW,hAX⟩ :=
    centered_seed ha (by omega) hx hx₂ X W hX (by omega) hNa
  obtain ⟨B,w,hB,hwb,hwb',hNB,hwW,hBY⟩ :=
    centered_seed hb (by omega) hy hy₂ Y W hY (by omega) hNb
  obtain ⟨C,u,hC,huc,huc',hNC,huW,hCZ⟩ :=
    centered_seed hc hcd hz hz₂ Z W hZ (by omega) hNc
  have hwv := equal_centered hwb hwb' hva hva' (hwW.trans hvW.symm)
  have huv := equal_centered huc huc' hva hva' (huW.trans hvW.symm)
  subst w
  subst u
  obtain ⟨t,ht,htd,hv₂⟩ := common_extension (by omega) hW₂ hva hva' hvW
  have hA₂ := shared_roots hd hv₂ hNA
  have hB₂ := shared_roots hd hv₂ hNB
  have hC₂ := shared_roots hd hv₂ hNC
  have ht₀ : t = 0 := by
    by_contra hn
    exact hmin t (by omega) htd ⟨A,hA₂⟩ ⟨B,hB₂⟩ ⟨C,hC₂⟩ ⟨v,hv₂⟩
  subst t
  simp only [mul_zero,zero_add] at hv₂ hA₂ hB₂ hC₂
  have hsa : A = 1 := by nlinarith only [hA,hA₂]
  have hsb : B = 1 := by nlinarith only [hB,hB₂]
  have hsc : C = 1 := by nlinarith only [hC,hC₂]
  subst C
  subst A
  subst B
  have hε : v = 1 ∨ v = -1 := by
    have hh : (v-1)*(v+1)=0 := by linear_combination hv₂
    rcases mul_eq_zero.mp hh with h|h <;> omega
  have he := hd.trans hde
  obtain ⟨i,hi,ei⟩ := quadratic_parameter ha he hX hX₂ (Or.inl rfl) hAX
  obtain ⟨j,hj,ej⟩ := quadratic_parameter hb he hY hY₂ (Or.inl rfl) hBY
  obtain ⟨k,hk,ek⟩ := quadratic_parameter hc he hZ hZ₂ (Or.inl rfl) hCZ
  obtain ⟨l,hl,el⟩ := quadratic_parameter hd he hW hW₂ hε hvW
  exact ⟨i,j,k,l,hi,hj,hk,hl,v,hε,ei,ej,ek,el⟩

lemma coefficient_gap {a c d s x : ℤ} (ha : 0 < a) (hac : a < c) (hcd : c < d)
    (hs : 0 < s) (hx : 0 < x) (hs₂ : s^2 = a*c+1) (hx₂ : x^2 = a*d+1) :
    3 ≤ d-c := by
  have has : a < s := by
    by_contra! h
    nlinarith only [mul_self_le_mul_self hs.le h,mul_lt_mul_of_pos_left hac ha,hs₂]
  have hsx : s < x := by
    by_contra! h
    nlinarith only [mul_self_le_mul_self hx.le h,mul_lt_mul_of_pos_left hcd ha,hx₂,hs₂]
  by_contra! h
  have h₂ := mul_le_mul_of_nonneg_left (show d-c ≤ 2 by omega) ha.le
  have h₃ := mul_self_le_mul_self (show 0 ≤ s+1 by omega) (show s+1 ≤ x by omega)
  nlinarith only [h₂,h₃,hx₂,hs₂,has]

lemma index_lt_of_gap {a b i j ε N : ℤ} (ha : 0 < a) (hi : 0 < i) (hj : 0 < j)
    (hleft : N=i*(a*i+1)) (hright : N=j*(b*j+ε)) (hε : ε ≤ 1)
    (hgap : 1-ε < b-a) : j < i := by
  by_contra! h
  have hmul := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hi.le h) ha.le
  have hstep := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (show 0 ≤ b-a by omega)
  have hstrict := mul_lt_mul_of_pos_left (show 1-ε < (b-a)*j by nlinarith only [hgap,hstep]) hj
  nlinarith only [h,hleft,hright,hmul,hstrict]

/-- Even with the negative sign at d, the divisor indices are strictly decreasing. -/
lemma ordered_parameters {a b c d s x N i j k l ε : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hs : 0 < s) (hx : 0 < x) (hs₂ : s^2 = a*c+1) (hx₂ : x^2 = a*d+1)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hε : ε=1 ∨ ε= -1)
    (hei : N=i*(a*i+1)) (hej : N=j*(b*j+1)) (hek : N=k*(c*k+1))
    (hel : N=l*(d*l+ε)) : l < k ∧ k < j ∧ j < i ∧ i*(i+1) ≤ N := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hgap := coefficient_gap ha (hab.trans hbc) hcd hs hx hs₂ hx₂
  have hε₁ : ε ≤ 1 := by rcases hε with rfl|rfl <;> omega
  have hcg : 1-ε < d-c := by rcases hε with rfl|rfl <;> omega
  refine ⟨index_lt_of_gap hc hk hl hek hel hε₁ hcg,
    index_lt_of_gap hb hj hk hej hek (by decide) (by omega),
    index_lt_of_gap ha hi hj hei hej (by decide) (by omega),?_⟩
  nlinarith only [hei,mul_nonneg (show 0 ≤ a-1 by omega) (sq_nonneg i)]

lemma recover_coefficient {N a i ε : ℤ} (hi : i ≠ 0) (he : N=i*(a*i+ε)) :
    i^2 ∣ N-ε*i ∧ (N-ε*i)/i^2=a := by
  have he' : N-ε*i = i^2*a := by rw [he]; ring
  rw [he']
  exact ⟨⟨a,rfl⟩,Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hi)⟩


-- Up to the verified cutoff the largest index has at most one eligible square partner.
set_option maxRecDepth 16384 in
lemma min_divisor_size {N i j k : ℤ} (hk : 2 ≤ k) (hkj : k < j) (hji : j < i)
    (hiN : i*(i+1) ≤ N) (hi : i^2 ∣ N-i) (hj : j^2 ∣ N-j) (hk' : k^2 ∣ N-k)
    (hab : IsSquare (((N-i)/i^2)*((N-j)/j^2)+1))
    (hac : IsSquare (((N-i)/i^2)*((N-k)/k^2)+1)) : 10000 < N := by
  let C (n p : ℤ) := (Finset.Ico 2 p).filter fun q =>
    q^2 ∣ n-q ∧ let v := ((n-p)/p^2)*((n-q)/q^2)+1; (Int.sqrt v)^2 = v
  have checked : ∀ p ∈ Finset.Icc (4:ℤ) 99,
      ∀ a ∈ Finset.Icc 1 (10000/p^2), (C (a*p^2+p) p).card ≤ 1 := by decide +kernel
  by_contra! hN
  have hi₀ : 4 ≤ i := by omega
  have hi₁ : i ≤ 99 := by
    by_contra! h
    have := mul_self_le_mul_self (by norm_num : (0:ℤ) ≤ 100) (show 100 ≤ i by omega)
    nlinarith
  let a := (N-i)/i^2
  have heq : a*i^2 = N-i := Int.ediv_mul_cancel hi
  have hip : 0 < i^2 := sq_pos_of_pos (by omega)
  have ha : 1 ≤ a := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) hip.le
    nlinarith
  have hb : a ≤ 10000/i^2 := (Int.le_ediv_iff_mul_le hip).mpr (by omega)
  have count := checked i (Finset.mem_Icc.mpr ⟨hi₀,hi₁⟩) a (Finset.mem_Icc.mpr ⟨ha,hb⟩)
  rw [show a*i^2+i = N by omega] at count
  have part (q : ℤ) (hq : 2 ≤ q) (hq' : q < i) (hd : q^2 ∣ N-q)
      (hs : IsSquare (((N-i)/i^2)*((N-q)/q^2)+1)) : q ∈ C N i := by
    obtain ⟨w,hw⟩ := hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq,hq'⟩, hd,
      (pow_two _).trans ((Int.exists_mul_self _).mp ⟨w,hw.symm⟩)⟩
  exact hkj.ne (Finset.card_le_one.mp count _ (part k hk (hkj.trans hji) hk' hac)
    _ (part j (by omega) hji hj hab))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030063.main := by
  intro plus minus exists_five
  obtain ⟨a,b,c,d,e,r,s,t,x,y,z,X,Y,Z,W,ha,hab,hbc,hcd,hde,
    hr,hs,ht,hx,hy,hz,hX,hY,hZ,hW,hr₂,hs₂,ht₂,hx₂,hy₂,hz₂,hX₂,hY₂,hZ₂,hW₂,hmin⟩ :=
    minimal_witnesses exists_five
  obtain ⟨i,j,k,l,hi,hj,hk,hl,ε,hε,hei,hej,hek,hel⟩ := minimal_parameters
    ha hab hbc hcd hde hx hy hz hX hY hZ hW hx₂ hy₂ hz₂ hX₂ hY₂ hZ₂ hW₂ hmin
  let N := i*(a*i+1)
  have ei : N = i*(a*i+1) := rfl
  have ej : N = j*(b*j+1) := by dsimp [N]; linarith only [hei,hej]
  have ek : N = k*(c*k+1) := by dsimp [N]; linarith only [hei,hek]
  have el : N = l*(d*l+ε) := by dsimp [N]; linarith only [hei,hel]
  obtain ⟨hlk,hkj,hji,hN⟩ := ordered_parameters ha hab hbc hcd hs hx hs₂ hx₂
    hi hj hk hl hε ei ej ek el
  obtain ⟨di,ai⟩ := recover_coefficient hi.ne' ei
  obtain ⟨dj,bj⟩ := recover_coefficient hj.ne' ej
  obtain ⟨dk,ck⟩ := recover_coefficient hk.ne' ek
  obtain ⟨dl,dd⟩ := recover_coefficient hl.ne' el
  simp only [one_mul] at di dj dk ai bj ck
  have large : 10000 < N := min_divisor_size (by omega) hkj hji hN di dj dk
    (by rw [ai,bj]; exact root_isSquare hr₂) (by rw [ai,ck]; exact root_isSquare hs₂)
  have noquad :
      ¬ (IsSquare (a*b+1) ∧ IsSquare (a*c+1) ∧ IsSquare (b*c+1) ∧
         IsSquare (a*d+1) ∧ IsSquare (b*d+1) ∧ IsSquare (c*d+1)) := by
    rintro ⟨s₁,s₂,s₃,s₄,s₅,s₆⟩
    rcases hε with rfl|rfl
    · simp only [one_mul] at dl dd
      have p := plus N i j k l large hl hlk hkj hji hN di dj dk dl
      dsimp only at p
      rw [ai,bj,ck,dd] at p
      exact p ha hab hbc hcd s₁ s₂ s₃ s₄ s₅ s₆
    · simp only [neg_one_mul,sub_neg_eq_add] at dl dd
      have p := minus N i j k l large hl hlk hkj hji hN di dj dk dl
      dsimp only at p
      rw [ai,bj,ck,dd] at p
      exact p ha hab hbc hcd s₁ s₂ s₃ s₄ s₅ s₆
  exact noquad ⟨root_isSquare hr₂, root_isSquare hs₂, root_isSquare ht₂,
    root_isSquare hx₂, root_isSquare hy₂, root_isSquare hz₂⟩

end OMA.R_oeis_a030063_R3
