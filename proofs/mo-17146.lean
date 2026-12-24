import OMAStatements.S_mo_17146

/-!
Source: https://mathoverflow.net/questions/17146
Credit: @Cameron-Lyons (Codex)

For a lower bound the slopes must evaluate nonnegatively. Blowups and
relative cusps supply opposite slopes except for the first one when
n ≥ 3. The concurrent lines then give the second slope minus twice
the first. The resulting triangular basis forces every interior
weight to vanish. On surfaces, resolve the boundary and bound the
remaining constant, then test both ends of the interval.
-/

namespace OMA.S_mo_17146
noncomputable section
open Polynomial Finset
open scoped Classical



theorem edge {ι : Type} [Fintype ι] (Y : Piece) (Z : ι → Piece) (s : ι → ℤ)
    (h : ∀ i, (Z i).dim < Y.dim) (p q : ℕ) (hp : p ≤ Y.dim) (hq : q ≤ Y.dim)
    (he : p = Y.dim ∨ q = Y.dim) :
    virtualH Y Z s p q = (-1 : ℤ)^(p+q) * Y.h p q := by
  have hz : ∀ i, term (Z i) p q = 0 := by
    intro i
    have := h i
    exact if_neg (by omega)
  simp [virtualH, hz]
  exact if_pos ⟨hp,hq⟩

theorem signed (p q m : ℕ) :
    0 ≤ (-1 : ℤ)^(p+q) * ((-1 : ℤ)^(p+q) * m) := by
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact Int.natCast_nonneg _

def chartIso (n r : ℕ) : Chart n r ≃ ℂˣ × ℂ × (Fin r → ℂ) where
  toFun p := (Units.mk0 (p.val.1 - p.val.2.1^n)
    (sub_ne_zero.mpr (Ne.symm p.property)),p.val.2)
  invFun q := ⟨(q.1.val + q.2.1^n,q.2), by
    dsimp only
    exact (Ne.symm (fun h => q.1.ne_zero (add_eq_right.mp h)))⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (sub_add_cancel _ _) rfl
  right_inv q := by
    apply Prod.ext
    · apply Units.ext
      exact add_sub_cancel_right q.1.val (q.2.1^n)
    · rfl

theorem fiber_eq (n : ℕ) (hn : 2 ≤ n) : fiber n = X^(n-1) := by
  unfold fiber
  split
  · rename_i e
    subst n
    simp
  · rw [show n-1 = n-2+1 by omega, pow_succ]
    ring

theorem cusp_eq (n a : ℕ) (hn : 2 ≤ n) :
    cusp n a = X^n - C ((a : ℝ)+1) * X^(n-1) := by
  have h : (X : ℝ[X])^n = X * X^(n-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [cusp, fiber_eq n hn, h, map_add, map_add, map_one, map_ofNat]
  ring

theorem shifted (n : ℕ) (hn : 2 ≤ n) (B : ℝ) :
    ∃ a : ℕ, examples n (cusp n a) ∧ (cusp n a).coeff n = 1 ∧
      ∀ i < n, ((cusp n a).comp (X+1)).coeff i < B := by
  obtain ⟨a, ha⟩ := exists_nat_gt ((2 : ℝ)^n - B)
  refine ⟨a, Or.inr (Or.inl ⟨n,a,hn,le_rfl,id,by simp⟩), ?_, ?_⟩
  · rw [cusp_eq n a hn, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow,
      if_pos rfl, if_neg (by omega : n ≠ n-1)]
    ring
  · intro i hi
    rw [cusp_eq n a hn, sub_comp, pow_comp, mul_comp, pow_comp, X_comp, C_comp,
      coeff_sub, coeff_C_mul, coeff_X_add_one_pow, coeff_X_add_one_pow]
    have he : (n.choose i : ℝ) ≤ 2^n := by
      have h := single_le_sum (f := n.choose) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (show i < n+1 by omega))
      rw [Nat.sum_range_choose] at h
      exact_mod_cast h
    have hpos : (1 : ℝ) ≤ ↑((n-1).choose i) := by
      exact_mod_cast Nat.choose_pos (show i ≤ n-1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hpos (show (0 : ℝ) ≤ a+1 by positivity)
    linarith

def strip (n k : ℕ) : ℝ[X] := X^k * (X-1)^(n-1-k)

theorem slope (L : Weight) (n : ℕ) (P D : ℝ[X]) (B : ℝ)
    (h : ∀ f, examples n f → B ≤ L f)
    (hw : ∀ a : ℕ, examples n (P + C (a : ℝ) * D)) : 0 ≤ L D := by
  by_contra! ht
  obtain ⟨a,ha⟩ := exists_nat_gt ((L P - B) / (-L D))
  have e := h _ (hw a)
  rw [map_add, C_mul', map_smul, smul_eq_mul] at e
  have he := (div_lt_iff₀ (neg_pos.mpr ht)).mp ha
  linarith

theorem pos_strip (L : Weight) (n : ℕ) (B : ℝ)
    (h : ∀ f, examples n f → B ≤ L f) (k : ℕ) (h0 : 0 < k) (hk : k < n) :
    0 ≤ L (strip n k) := by
  refine slope L n (pointsBlown (k+1) 0 * (X-1)^(n-(k+1))) _ B h ?_
  intro a
  refine Or.inl ⟨k+1,a,by omega,hk,?_⟩
  simp only [pointsBlown, strip, Nat.add_sub_cancel, Nat.cast_zero, map_zero,
    show n-1-k = n-(k+1) by omega]
  ring

theorem neg_strip (L : Weight) (n : ℕ) (B : ℝ)
    (h : ∀ f, examples n f → B ≤ L f) (k : ℕ) (h0 : 0 < k) (hk : k < n)
    (hc : k = 1 → n = 2) : L (strip n k) ≤ 0 := by
  rw [← neg_nonneg, ← map_neg]
  refine slope L n (cusp (k+1) 0 * (X-1)^(n-(k+1))) _ B h ?_
  intro a
  refine Or.inr (Or.inl ⟨k+1,a,by omega,hk,by omega,?_⟩)
  rw [cusp_eq _ _ (by omega), cusp_eq _ _ (by omega)]
  simp only [strip, Nat.add_sub_cancel, Nat.cast_zero, map_zero, map_add, map_one,
    show n-1-k = n-(k+1) by omega]
  ring

theorem initial_strip (L : Weight) (n : ℕ) (B : ℝ)
    (h : ∀ f, examples n f → B ≤ L f) (hn : 3 ≤ n) :
    L (strip n 1) ≤ 0 := by
  have h2 := neg_strip L n B h 2 (by decide) (by omega) (by omega)
  have he : 0 ≤ L (strip n 2 - (2 : ℝ) • strip n 1) := by
    refine slope L n (lines 0 * (X-1)^(n-3)) _ B h ?_
    intro a
    refine Or.inr (Or.inr ⟨a,hn,?_⟩)
    simp only [strip, lines, Nat.cast_zero, map_add, map_zero, map_ofNat, smul_eq_C_mul,
      show n-1-2 = n-3 by omega, show n-1-1 = (n-3)+1 by omega, pow_succ (X-1 : ℝ[X]) (n-3)]
    ring
  rw [map_sub, map_smul, smul_eq_mul] at he
  linarith

theorem strips_vanish (L : Weight) (n : ℕ) (B : ℝ)
    (h : ∀ f, examples n f → B ≤ L f) (k : ℕ) (h0 : 0 < k) (hk : k < n) :
    L (strip n k) = 0 := by
  refine le_antisymm ?_ (pos_strip L n B h k h0 hk)
  by_cases e : k = 1 ∧ 3 ≤ n
  · rw [e.1]
    exact initial_strip L n B h e.2
  exact neg_strip L n B h k h0 hk (by omega)

theorem descend (L : Weight) (n : ℕ) (B : ℝ)
    (h : ∀ f, examples n f → B ≤ L f) (d k j : ℕ)
    (he : d + k + j + 1 = n) (hk : 0 < k) : L (X^k * (X-1)^j) = 0 := by
  induction d generalizing k j with
  | zero =>
    have hj : j = n-1-k := by omega
    rw [hj]
    exact strips_vanish L n B h k hk (by omega)
  | succ d ih =>
    have hi : (X : ℝ[X])^k * (X-1)^j =
        X^(k+1)*(X-1)^j - X^k * (X-1)^(j+1) := by ring
    rw [hi, map_sub, ih (k+1) j (by omega) (by omega), ih k (j+1) (by omega) hk,
      sub_zero]

theorem kills (L : Weight) (n : ℕ) (B : ℝ)
    (h : ∀ f, examples n f → B ≤ L f) (k : ℕ) (hk : 0 < k) (hk' : k < n) :
    L (X^k) = 0 := by
  simpa using descend L n B h (n-1-k) k 0 (by omega) hk

theorem opposite (L : Weight) (n : ℕ) (h : ∃ k, 0 < k ∧ k < n ∧ L (X^k) ≠ 0) (B : ℝ) :
    (∃ P, examples n P ∧ L P < B) ∧ (∃ P, examples n P ∧ B < L P) := by
  obtain ⟨k,hk,hk',hne⟩ := h
  constructor
  · by_contra! hb
    exact hne (kills L n B hb k hk hk')
  · by_contra! hb
    have hneg : ∀ P, examples n P → -B ≤ (-L) P := by
      intro P hp
      exact neg_le_neg (hb P hp)
    exact hne (neg_eq_zero.mp (kills (-L) n (-B) hneg k hk hk'))

theorem graphBound (v r e c q g : ℕ) (hc : c ≤ 2) (hv : v ≤ r+c) (he : e ≤ c)
    (hq : q ≤ g) (hb : g+r+c ≤ q+1+v) :
    -1 ≤ constantTerm v r e ∧ constantTerm v r e ≤ 2 ∧
      (e < c → constantTerm v r e ≤ 1) := by
  have h1 : (v : ℝ) ≤ r + 2 := by exact_mod_cast (show v ≤ r+2 by omega)
  have h2 : (r : ℝ) + e ≤ v + 1 := by exact_mod_cast (show r+e ≤ v+1 by omega)
  unfold constantTerm
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) e], by linarith, ?_⟩
  intro he'
  have h3 : (r : ℝ) + e ≤ v := by exact_mod_cast (show r+e ≤ v by omega)
  linarith

theorem surfacePair (L : Weight) (b t : ℝ) :
    L (surface b t) = L (X^2) + b * L X + t * L 1 := by
  have he : (C t : ℝ[X]) = t • (1 : ℝ[X]) := by rw [smul_eq_C_mul, mul_one]
  rw [surface, he, C_mul', map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

def tests (o : Bool) (L : Weight) (B : ℝ) := ∀ P, surfaceTests o P → B ≤ L P

theorem spread {o : Bool} {L : Weight} {B : ℝ}
    (h : L X = 0 ∧ B ≤ L (surface 0 (-1)) ∧ B ≤ L (surface 0 (upper o)))
    (b t : ℝ) (ht : -1 ≤ t) (ht' : t ≤ upper o) : B ≤ L (surface b t) := by
  obtain ⟨he,hlo,hup⟩ := h
  rw [surfacePair, he, mul_zero, add_zero]
  rw [surfacePair, zero_mul, add_zero] at hlo hup
  rcases le_total 0 (L 1) with h'|h'
  · exact hlo.trans (add_le_add_right (mul_le_mul_of_nonneg_right ht h') _)
  · exact hup.trans (add_le_add_right (mul_le_mul_of_nonpos_right ht' h') _)

theorem needs {o : Bool} {L : Weight} {B : ℝ} (h : tests o L B) :
    L X = 0 ∧ B ≤ L (surface 0 (-1)) ∧ B ≤ L (surface 0 (upper o)) := by
  have hX : L X = 0 := by
    simpa using kills L 2 B (fun P hp => h P (.inl hp)) 1 (by decide) (by decide)
  refine ⟨hX, ?_, ?_⟩
  · apply h
    refine Or.inr (Or.inl ?_)
    simp [surface]
    ring
  · cases o with
    | true =>
      have e := h ((X-1)^2) (.inr (.inr (.inl rfl)))
      rw [show (X-1 : ℝ[X])^2 = surface (-2) 1 by norm_num [surface, map_ofNat]; ring,
        surfacePair,hX] at e
      simpa [surfacePair,hX,upper] using e
    | false =>
      have e := h ((X-1)^2 + C 12 * X + 1) (.inr (.inr (.inr ⟨rfl,rfl⟩)))
      rw [show (X-1 : ℝ[X])^2 + C 12 * X + 1 = surface 10 2 by norm_num [surface, map_ofNat]; ring,
        surfacePair,hX] at e
      simpa [surfacePair,hX,upper] using e

theorem surface_form {o : Bool} {P : ℝ[X]} (h : surfaceTests o P) :
    ∃ b t : ℝ, P = surface b t ∧ -1 ≤ t ∧ t ≤ upper o := by
  have he : 1 ≤ upper o := by cases o <;> norm_num [upper]
  rcases h with (h|h|⟨a,ha,_⟩)|rfl|rfl|⟨rfl,rfl⟩
  · obtain ⟨m,a,hm,hm',rfl⟩ := h
    have : m = 2 := by omega
    subst m
    exact ⟨a,0,by simp [pointsBlown,surface],by norm_num,by linarith⟩
  · obtain ⟨m,a,hm,hm',_,rfl⟩ := h
    have : m = 2 := by omega
    subst m
    refine ⟨-((a : ℝ)+1),0,?_,by norm_num,by linarith⟩
    rw [cusp_eq 2 a (by decide)]
    simp [surface, sub_eq_add_neg]; ring
  · omega
  · exact ⟨0,-1,by norm_num [surface, map_ofNat]; ring,le_rfl,by linarith⟩
  · exact ⟨-2,1,by norm_num [surface, map_ofNat]; ring,by norm_num,he⟩
  · exact ⟨10,2,by norm_num [surface, map_ofNat]; ring,by norm_num,le_rfl⟩

theorem surface_test (o : Bool) (L : Weight) (B : ℝ) :
    tests o L B ↔ L X = 0 ∧ B ≤ L (surface 0 (-1)) ∧ B ≤ L (surface 0 (upper o)) := by
  refine ⟨needs,?_⟩
  intro he P hp
  obtain ⟨b,t,rfl,ht,ht'⟩ := surface_form hp
  exact spread he b t ht ht'

theorem virtualPositivity :
    (∀ (ι : Type) [Fintype ι] (Y : Piece) (Z : ι → Piece) (s : ι → ℤ),
      Y.h Y.dim Y.dim = 1 → (∀ i, (Z i).dim < Y.dim) →
      virtualH Y Z s Y.dim Y.dim = 1 ∧
        ∀ q ≤ Y.dim, 0 ≤ (-1 : ℤ)^(Y.dim+q) * virtualH Y Z s Y.dim q ∧
          0 ≤ (-1 : ℤ)^(q+Y.dim) * virtualH Y Z s q Y.dim) ∧
    (∀ n a : ℕ, (n,n*a) + (0,a+2) = anti n (n*a+a)) ∧
    (∀ n r, ∃ e : Chart n r ≃ ℂˣ × ℂ × (Fin r → ℂ),
      (∀ p, ((e p).1 : ℂ) = p.val.1 - p.val.2.1 ^ n ∧ (e p).2 = p.val.2) ∧
      ∀ q, (e.symm q).val = ((q.1 : ℂ) + q.2.1 ^ n, q.2)) ∧
    (∀ (m : ℕ) (x y z w u t : ℂ),
      (t*y)^(m+1) * (1+t*z)^2 - (t*x)^(m+2)*(w+t*u) =
        t^(m+1)*(y^(m+1)*(1+t*z)^2 - t*x^(m+2)*(w+t*u))) ∧
    (∀ n ≥ 2, ∀ B : ℝ, ∃ a : ℕ, examples n (cusp n a) ∧
      (cusp n a).coeff n = 1 ∧
      ∀ i < n, ((cusp n a).comp (X+1)).coeff i < B) ∧
    (∀ n ≥ 2, ∀ L : Weight, (∃ k : ℕ, 0 < k ∧ k < n ∧ L (X^k) ≠ 0) →
       ∀ B : ℝ, (∃ P, examples n P ∧ L P < B) ∧ (∃ P, examples n P ∧ B < L P)) ∧
    (∀ (v r e c q g : ℕ), c ≤ 2 → v ≤ r+c → e ≤ c → q ≤ g →
      g+r+c ≤ q+1+v →
      -1 ≤ constantTerm v r e ∧ constantTerm v r e ≤ 2 ∧
        (e < c → constantTerm v r e ≤ 1)) ∧
    (∀ (o : Bool) (L : Weight) (B : ℝ),
      ((∀ P, surfaceTests o P → B ≤ L P) ↔
        (L X = 0 ∧ B ≤ L (surface 0 (-1)) ∧ B ≤ L (surface 0 (upper o)))) ∧
      ((∀ P, surfaceTests o P → B ≤ L P) →
        ∀ b t, -1 ≤ t → t ≤ upper o → B ≤ L (surface b t))) := by
  refine ⟨?_,?_,?_,?_,shifted,fun n _ L => opposite L n,graphBound,?_⟩
  · intro ι _ Y Z s hY hZ
    constructor
    · rw [edge Y Z s hZ _ _ le_rfl le_rfl (Or.inl rfl), hY, pow_add, ← mul_pow]
      simp
    · intro q hq
      rw [edge Y Z s hZ _ _ le_rfl hq (Or.inl rfl),
        edge Y Z s hZ _ _ hq le_rfl (Or.inr rfl)]
      exact ⟨signed _ _ _,signed _ _ _⟩
  · intro n a
    simp [anti, Nat.add_assoc]
  · exact fun n r => ⟨chartIso n r, fun _ => ⟨rfl,rfl⟩, fun _ => rfl⟩
  · intro m x y z w u t
    ring
  · intro o L B
    exact ⟨surface_test o L B, fun h => spread (needs h)⟩

end
end OMA.S_mo_17146

open OMA.S_mo_17146

theorem OMA.solution : type_of% @OMA.S_mo_17146.main := by
  exact virtualPositivity
