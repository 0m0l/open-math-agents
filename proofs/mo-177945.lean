import OMAStatements.S_mo_177945
import Mathlib

namespace OMA_H_S
open OMA.S_mo_177945

lemma cl2 {G : Type*} [AddCommGroup G] (b : Fin 2 → G) (x : G) :
    x ∈ AddSubgroup.closure (Set.range b) ↔ ∃ p q : ℤ, p • b 0 + q • b 1 = x := by
  have : Set.range b = {b 0, b 1} := by
    ext y; simp [Fin.exists_fin_two, eq_comm]
  rw [this, AddSubgroup.mem_closure_pair]

lemma quadO (K : Type*) [Field K] [Algebra ℚ K] (O : Subring K)
    (h : IsFullLattice 2 O.toAddSubgroup) : ∃ θ ∈ O, O = Subring.closure {θ} := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨b, hb, hO⟩ := h
  have mem : ∀ x : K, x ∈ O ↔ ∃ p q : ℤ, p • b 0 + q • b 1 = x := by
    intro x
    rw [← cl2 b x, ← hO]; rfl
  obtain ⟨m, n, h1⟩ := (mem 1).1 O.one_mem
  have hg : Int.gcd m n = 1 := by
    set d := Int.gcd m n with hd
    have hd0 : d ≠ 0 := by
      intro h0
      rw [hd, Int.gcd_eq_zero_iff] at h0
      rw [h0.1, h0.2] at h1
      simp at h1
    obtain ⟨m', hm⟩ : (d:ℤ) ∣ m := Int.gcd_dvd_left _ _
    obtain ⟨n', hn⟩ : (d:ℤ) ∣ n := Int.gcd_dvd_right _ _
    have hdK : (d:K) ≠ 0 := by exact_mod_cast hd0
    have hinv : ((d:K))⁻¹ ∈ O := by
      have e : ((d:K))⁻¹ = m' • b 0 + n' • b 1 := by
        apply inv_eq_of_mul_eq_one_right
        rw [← h1, hm, hn]
        simp only [zsmul_eq_mul]; push_cast; ring
      rw [e]; exact (mem _).2 ⟨_, _, rfl⟩
    obtain ⟨p, q, hpq⟩ := (mem _).1 (O.pow_mem hinv 2)
    have hli := Fintype.linearIndependent_iff.1 hb
    have key := hli ![((m - (d:ℤ)^2 * p : ℤ) : ℚ), ((n - (d:ℤ)^2 * q : ℤ) : ℚ)] (by
      have e2 : (d:K)^2 * (p • b 0 + q • b 1) = 1 := by
        rw [hpq]; field_simp
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Algebra.smul_def, map_intCast]
      simp only [zsmul_eq_mul] at e2 h1
      push_cast
      linear_combination h1 - e2)
    have k0 := key 0
    have k1 := key 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_eq_zero, sub_eq_zero] at k0 k1
    have : d^2 ∣ d := by
      have := Int.dvd_gcd (a := m) (b := n) (c := d^2) (by push_cast; exact ⟨p, k0⟩) (by push_cast; exact ⟨q, k1⟩)
      rwa [← hd] at this
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) this
    have : d ≤ 1 := by
      by_contra hc
      have : d * 2 ≤ d * d := Nat.mul_le_mul_left d (by omega)
      rw [pow_two] at hle
      omega
    omega
  have bz := Int.gcd_eq_gcd_ab m n
  rw [hg] at bz
  set u := Int.gcdA m n
  set v := Int.gcdB m n
  have bzK : (1:K) = m * u + n * v := by exact_mod_cast bz
  set θ : K := (-v) • b 0 + u • b 1 with hθ
  have θO : θ ∈ O := (mem _).2 ⟨_, _, rfl⟩
  refine ⟨θ, θO, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨p, q, rfl⟩ := (mem x).1 hx
    have tm : θ ∈ Subring.closure {θ} := Subring.subset_closure rfl
    have e0 : b 0 = (u:K) - n * θ := by
      simp only [zsmul_eq_mul] at h1 hθ
      push_cast at hθ
      linear_combination (b 0) * bzK + (u:K) * h1 + (n:K) * hθ
    have e1 : b 1 = (v:K) + m * θ := by
      simp only [zsmul_eq_mul] at h1 hθ
      push_cast at hθ
      linear_combination (b 1) * bzK + (v:K) * h1 - (m:K) * hθ
    have h0 : b 0 ∈ Subring.closure {θ} := by
      rw [e0]; exact sub_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) tm)
    have h1' : b 1 ∈ Subring.closure {θ} := by
      rw [e1]; exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) tm)
    exact add_mem (zsmul_mem h0 _) (zsmul_mem h1' _)
  · rw [Subring.closure_le]; simpa using θO

lemma quadL (K : Type*) [Field K] [Algebra ℚ K] (hK : Module.finrank ℚ K = 2) (L : AddSubgroup K)
    (h : IsFullLattice 2 L) : ∃ L' : AddSubgroup K, fracMul L L' = (multRing L).toAddSubgroup := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨e, he, hL⟩ := h
  have hli := Fintype.linearIndependent_iff.1 he
  have he0 : e 0 ≠ 0 := he.ne_zero 0
  set τ := e 1 / e 0 with hτ
  have e1 : e 1 = e 0 * τ := by rw [hτ]; field_simp
  have ind : ∀ x y : ℚ, (x:K) + y * τ = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have := hli ![x, y] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Algebra.smul_def, eq_ratCast]
      rw [e1]; linear_combination (e 0) * hxy)
    exact ⟨this 0, this 1⟩
  have hsp : ∃ r s : ℚ, τ^2 = r * τ + s := by
    have li : LinearIndependent ℚ ![(1:K), τ] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Algebra.smul_def, eq_ratCast, mul_one] at hg
      have := ind _ _ hg
      intro i; fin_cases i
      · exact this.1
      · exact this.2
    have sp := li.span_eq_top_of_card_eq_finrank (by simp [hK])
    have : τ^2 ∈ Submodule.span ℚ (Set.range ![(1:K), τ]) := by rw [sp]; trivial
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 this
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Algebra.smul_def, eq_ratCast, mul_one] at hg
    exact ⟨g 1, g 0, by rw [← hg]; ring⟩
  obtain ⟨a, b, c, ha, hq, α, β, γ, bz⟩ : ∃ a b c : ℤ, a ≠ 0 ∧ (a:K) * τ^2 + b * τ + c = 0 ∧
      ∃ α β γ : ℤ, α * a + β * b + γ * c = 1 := by
    obtain ⟨r, s, hrs⟩ := hsp
    set A : ℤ := r.den * s.den with hA
    set B : ℤ := -(r.num * s.den) with hB
    set C : ℤ := -(s.num * r.den) with hC
    have hA0 : A ≠ 0 := by
      rw [hA]; exact mul_ne_zero (by exact_mod_cast r.den_nz) (by exact_mod_cast s.den_nz)
    have hr : (r:K) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
    have hs : (s:K) * s.den = s.num := by exact_mod_cast s.mul_den_eq_num
    have eq0 : (A:K) * τ^2 + B * τ + C = 0 := by
      rw [hA, hB, hC]; push_cast
      linear_combination ((r.den:K) * s.den) * hrs + ((s.den:K) * τ) * hr + (r.den:K) * hs
    set g1 := Int.gcd A B with hg1
    set g := Int.gcd g1 C with hg
    have g0 : (g:ℤ) ≠ 0 := by
      intro h0
      have h0' : Int.gcd g1 C = 0 := by exact_mod_cast h0
      rw [Int.gcd_eq_zero_iff] at h0'
      have : g1 = 0 := by exact_mod_cast h0'.1
      rw [hg1, Int.gcd_eq_zero_iff] at this
      exact hA0 this.1
    have gg1 : (g:ℤ) ∣ g1 := Int.gcd_dvd_left _ _
    obtain ⟨a, ha⟩ : (g:ℤ) ∣ A := gg1.trans (Int.gcd_dvd_left _ _)
    obtain ⟨b, hb⟩ : (g:ℤ) ∣ B := gg1.trans (Int.gcd_dvd_right _ _)
    obtain ⟨c, hc⟩ : (g:ℤ) ∣ C := Int.gcd_dvd_right _ _
    have b1 : (g1:ℤ) = A * Int.gcdA A B + B * Int.gcdB A B := Int.gcd_eq_gcd_ab A B
    have b2 : (g:ℤ) = g1 * Int.gcdA g1 C + C * Int.gcdB g1 C := Int.gcd_eq_gcd_ab g1 C
    refine ⟨a, b, c, ?_, ?_, Int.gcdA A B * Int.gcdA g1 C, Int.gcdB A B * Int.gcdA g1 C,
      Int.gcdB g1 C, ?_⟩
    · intro h0; rw [h0, mul_zero] at ha; exact hA0 ha
    · have gK : ((g:ℤ):K) ≠ 0 := by exact_mod_cast g0
      apply mul_left_cancel₀ gK
      rw [ha, hb, hc] at eq0
      push_cast at eq0 ⊢
      linear_combination eq0
    · apply mul_left_cancel₀ g0
      rw [mul_one]
      have key : (g:ℤ) = (A * Int.gcdA A B + B * Int.gcdB A B) * Int.gcdA g1 C + C * Int.gcdB g1 C := by
        rw [← b1]; exact b2
      revert key
      generalize Int.gcdA g1 C = x
      generalize Int.gcdB g1 C = y
      generalize Int.gcdA A B = z
      generalize Int.gcdB A B = w
      intro key
      linear_combination (-1 : ℤ) * key - x * z * ha - x * w * hb - y * hc
  have aK : (a:K) ≠ 0 := by exact_mod_cast ha
  have bzK : (α:K) * a + β * b + γ * c = 1 := by exact_mod_cast bz
  set τ' : K := -b/a - τ with hτ'
  have at' : (a:K) * τ' = -b - a * τ := by rw [hτ']; field_simp
  have tt : (a:K) * (τ * τ') = c := by
    linear_combination τ * at' - hq
  have mL : ∀ x, x ∈ L ↔ ∃ p q : ℤ, (p:K) * e 0 + q * (e 0 * τ) = x := by
    intro x
    rw [hL, cl2 e x]; simp only [zsmul_eq_mul, e1]
  have mR : ∀ p q : ℤ, (p:K) + q * (a * τ) ∈ multRing L := by
    intro p q y hy
    obtain ⟨i, j, rfl⟩ := (mL y).1 hy
    refine (mL _).2 ⟨p * i - q * j * c, p * j + q * a * i - q * j * b, ?_⟩
    push_cast
    linear_combination (-(q:K) * j * e 0) * hq
  have mR' : ∀ x, x ∈ multRing L → ∃ p q : ℤ, (p:K) + q * (a * τ) = x := by
    intro x hx
    have h0 : e 0 ∈ L := (mL _).2 ⟨1, 0, by simp⟩
    have h1 : e 0 * τ ∈ L := (mL _).2 ⟨0, 1, by simp⟩
    obtain ⟨p, q, hpq⟩ := (mL _).1 (hx _ h0)
    have xe : x = p + q * τ := by
      apply mul_right_cancel₀ he0
      rw [← hpq]; ring
    obtain ⟨i, j, hij⟩ := (mL _).1 (hx _ h1)
    have E : (i:K) + j * τ = p * τ + q * τ^2 := by
      apply mul_right_cancel₀ he0
      rw [xe] at hij
      linear_combination hij
    have := ind ((a * i + q * c : ℤ) : ℚ) ((a * j - a * p + q * b : ℤ) : ℚ) (by
      push_cast
      linear_combination (a:K) * E + (q:K) * hq)
    have k1 : a * i + q * c = 0 := by exact_mod_cast this.1
    have k2 : a * j - a * p + q * b = 0 := by exact_mod_cast this.2
    have : a ∣ q := by
      have hc' : a ∣ q * c := ⟨-i, by linear_combination k1⟩
      have hb' : a ∣ q * b := ⟨p - j, by linear_combination k2⟩
      have e : q = α * (a * q) + β * (q * b) + γ * (q * c) := by linear_combination (-q) * bz
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right hb' _))
        (dvd_mul_of_dvd_right hc' _)
    obtain ⟨k, hk⟩ := this
    refine ⟨p, k, ?_⟩
    rw [xe, hk]; push_cast; ring
  set f : Fin 2 → K := ![a / e 0, a * τ' / e 0] with hf
  refine ⟨AddSubgroup.closure (Set.range f), le_antisymm ?_ ?_⟩
  · unfold fracMul
    rw [AddSubgroup.closure_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    obtain ⟨i, j, rfl⟩ := (mL x).1 hx
    obtain ⟨k, l, rfl⟩ := (cl2 f y).1 hy
    have E : ((i:K) * e 0 + j * (e 0 * τ)) * (k • f 0 + l • f 1) =
        ((i*k*a - i*l*b + j*l*c : ℤ) : K) + ((j*k - i*l : ℤ) : K) * (a * τ) := by
      simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zsmul_eq_mul]
      push_cast
      field_simp
      linear_combination ((i:K) * l) * at' + ((j:K) * l) * tt
    rw [E]; exact mR _ _
  · intro x hx
    obtain ⟨p, q, rfl⟩ := mR' x hx
    set M := fracMul L (AddSubgroup.closure (Set.range f)) with hM
    have gen : ∀ x ∈ L, ∀ i : Fin 2, x * f i ∈ M := fun x hx i =>
      AddSubgroup.subset_closure ⟨x, hx, f i, AddSubgroup.subset_closure ⟨i, rfl⟩, rfl⟩
    have h0 : e 0 ∈ L := (mL _).2 ⟨1, 0, by simp⟩
    have h1 : e 0 * τ ∈ L := (mL _).2 ⟨0, 1, by simp⟩
    have ma : (a:K) ∈ M := by
      have E : e 0 * f 0 = a := by simp [hf]; field_simp
      rw [← E]; exact gen _ h0 0
    have mat : (a:K) * τ ∈ M := by
      have E : e 0 * τ * f 0 = a * τ := by simp [hf]; field_simp
      rw [← E]; exact gen _ h1 0
    have mat' : (a:K) * τ' ∈ M := by
      have E : e 0 * f 1 = a * τ' := by simp [hf]; field_simp
      rw [← E]; exact gen _ h0 1
    have mc : (c:K) ∈ M := by
      have E : e 0 * τ * f 1 = c := by
        rw [← tt]; simp [hf]; field_simp
      rw [← E]; exact gen _ h1 1
    have mb : (b:K) ∈ M := by
      have E : (b:K) = -(a * τ') - a * τ := by rw [at']; ring
      rw [E]; exact sub_mem (neg_mem mat') mat
    have m1 : (1:K) ∈ M := by
      rw [← bzK]
      simp only [← zsmul_eq_mul]
      exact add_mem (add_mem (zsmul_mem ma _) (zsmul_mem mb _)) (zsmul_mem mc _)
    have := add_mem (zsmul_mem m1 p) (zsmul_mem mat q)
    simpa only [zsmul_eq_mul, mul_one] using this

def v3 (x y z : ℤ) : QCube2 := ⟨x, 2*y, 2*z⟩

lemma v3_add (x y z x' y' z' : ℤ) : v3 x y z + v3 x' y' z' = v3 (x+x') (y+y') (z+z') := by
  show QCube2.mk _ _ _ = QCube2.mk _ _ _
  simp only [v3]; congr 1 <;> push_cast <;> ring
lemma v3_neg (x y z : ℤ) : -v3 x y z = v3 (-x) (-y) (-z) := by
  show QCube2.mk _ _ _ = QCube2.mk _ _ _
  simp only [v3]; congr 1 <;> push_cast <;> ring
lemma v3_mul (x y z x' y' z' : ℤ) : v3 x y z * v3 x' y' z' =
    v3 (x*x' + 8*y*z' + 8*z*y') (x*y' + y*x' + 4*z*z') (x*z' + 2*y*y' + z*x') := by
  show QCube2.mk _ _ _ = QCube2.mk _ _ _
  simp only [v3]; congr 1 <;> push_cast <;> ring

def O : Subring QCube2 where
  carrier := {w | ∃ x y z : ℤ, w = v3 x y z}
  mul_mem' := by
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨x',y',z',rfl⟩
    exact ⟨_,_,_, v3_mul ..⟩
  one_mem' := ⟨1,0,0, by show QCube2.mk _ _ _ = QCube2.mk _ _ _; simp⟩
  add_mem' := by
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨x',y',z',rfl⟩
    exact ⟨_,_,_, v3_add ..⟩
  zero_mem' := ⟨0,0,0, by show QCube2.mk _ _ _ = QCube2.mk _ _ _; simp⟩
  neg_mem' := by
    rintro _ ⟨x,y,z,rfl⟩
    exact ⟨_,_,_, v3_neg ..⟩

def I : AddSubgroup QCube2 where
  carrier := {w | ∃ x y z : ℤ, w = v3 (8*x) y z}
  add_mem' := by
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨x',y',z',rfl⟩
    exact ⟨x+x',y+y',z+z', by rw [v3_add]; congr 1; ring⟩
  zero_mem' := ⟨0,0,0, by show QCube2.mk _ _ _ = QCube2.mk _ _ _; simp [v3]⟩
  neg_mem' := by
    rintro _ ⟨x,y,z,rfl⟩
    exact ⟨-x,-y,-z, by rw [v3_neg]; congr 1; ring⟩

lemma full (k : ℚ) (hk : k ≠ 0) (S : AddSubgroup QCube2) (n : ℤ) (hn : (n:ℚ) = k)
    (hS : ∀ w, w ∈ S ↔ ∃ x y z : ℤ, w = v3 (n*x) y z) : IsFullLattice 3 S := by
  let b : Fin 3 → QCube2 := ![v3 n 0 0, v3 0 1 0, v3 0 0 1]
  have sm : ∀ (q : ℚ) (w : QCube2), q • w = ⟨q * w.c0, q * w.c1, q * w.c2⟩ := by
    intro q w
    rw [Algebra.smul_def]
    change QCube2.mk (q * w.c0 + 2 * 0 * w.c2 + 2 * 0 * w.c1) (q * w.c1 + 0 * w.c0 + 2 * 0 * w.c2) (q * w.c2 + 0 * w.c1 + 0 * w.c0) = _
    congr 1 <;> ring
  have comb : ∀ x y z : ℤ, x • b 0 + y • b 1 + z • b 2 = v3 (n*x) y z := by
    intro x y z
    have zs : ∀ (m : ℤ) (w : QCube2), m • w = ⟨m * w.c0, m * w.c1, m * w.c2⟩ := by
      intro m w
      rw [zsmul_eq_mul]
      have c : (m : QCube2) = ⟨m, 0, 0⟩ := rfl
      rw [c]
      show QCube2.mk _ _ _ = QCube2.mk _ _ _
      congr 1 <;> dsimp <;> ring
    rw [zs, zs, zs]
    have ad : ∀ u v : QCube2, u + v = ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2⟩ := fun _ _ => rfl
    rw [ad, ad]
    simp only [b, v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    congr 1 <;> push_cast <;> ring
  refine ⟨b, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three, sm, sm, sm] at hg
    have h0 := congrArg QCube2.c0 hg
    have h1 := congrArg QCube2.c1 hg
    have h2 := congrArg QCube2.c2 hg
    change g 0 * (n:ℚ) + g 1 * ((0:ℤ):ℚ) + g 2 * ((0:ℤ):ℚ) = 0 at h0
    change g 0 * (2 * ((0:ℤ):ℚ)) + g 1 * (2 * ((1:ℤ):ℚ)) + g 2 * (2 * ((0:ℤ):ℚ)) = 0 at h1
    change g 0 * (2 * ((0:ℤ):ℚ)) + g 1 * (2 * ((0:ℤ):ℚ)) + g 2 * (2 * ((1:ℤ):ℚ)) = 0 at h2
    simp [hn] at h0 h1 h2
    intro i; fin_cases i
    · exact h0.resolve_right hk
    · exact h1
    · exact h2
  · have r : Set.range b = {b 0, b 1, b 2} := by
      ext w; simp [Fin.exists_fin_succ, eq_comm]
    apply le_antisymm
    · intro w hw
      obtain ⟨x,y,z,rfl⟩ := (hS w).1 hw
      rw [← comb]
      exact add_mem (add_mem (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (0 : Fin 3))) _)
        (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (1 : Fin 3))) _)) (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (2 : Fin 3))) _)
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine (hS _).2 ?_
      fin_cases i
      · exact ⟨1,0,0, by simp [b]⟩
      · exact ⟨0,1,0, by simp [b]⟩
      · exact ⟨0,0,1, by simp [b]⟩

lemma finr : Module.finrank ℚ QCube2 = 3 := by
  let f : QCube2 ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun w => ![w.c0, w.c1, w.c2]
      invFun := fun g => ⟨g 0, g 1, g 2⟩
      left_inv := fun w => rfl
      right_inv := fun g => by ext i; fin_cases i <;> rfl
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun q w => by
        rw [Algebra.smul_def]
        ext i; fin_cases i
        · show q * w.c0 + 2 * 0 * w.c2 + 2 * 0 * w.c1 = q * w.c0; ring
        · show q * w.c1 + 0 * w.c0 + 2 * 0 * w.c2 = q * w.c1; ring
        · show q * w.c2 + 0 * w.c1 + 0 * w.c0 = q * w.c2; ring }
  rw [f.finrank_eq]; simp

lemma v3_inj {x y z x' y' z' : ℤ} (h : v3 x y z = v3 x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  simp only [v3, QCube2.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  refine ⟨by exact_mod_cast a, ?_, ?_⟩
  · have : (y:ℚ) = y' := by linarith
    exact_mod_cast this
  · have : (z:ℚ) = z' := by linarith
    exact_mod_cast this

lemma nonmono : ∀ θ ∈ O, O ≠ Subring.closure {θ} := by
  rintro θ ⟨a, b, c, rfl⟩ h
  let S : Subring QCube2 :=
    { carrier := {w | ∃ x y z k : ℤ, w = v3 x y z ∧ (2:ℤ) ∣ y - k*b ∧ (2:ℤ) ∣ z - k*c}
      mul_mem' := by
        rintro _ _ ⟨x,y,z,k,rfl,⟨s,hs⟩,⟨t,ht⟩⟩ ⟨x',y',z',k',rfl,⟨s',hs'⟩,⟨t',ht'⟩⟩
        have ey : y = k*b + 2*s := by omega
        have ez : z = k*c + 2*t := by omega
        have ey' : y' = k'*b + 2*s' := by omega
        have ez' : z' = k'*c + 2*t' := by omega
        refine ⟨_,_,_, x*k' + x'*k, v3_mul .., ?_, ?_⟩
        · exact ⟨x*s' + s*x' + 2*z*z', by rw [ey, ey']; ring⟩
        · exact ⟨x*t' + y*y' + t*x', by rw [ez, ez']; ring⟩
      one_mem' := ⟨1,0,0,0, by show QCube2.mk _ _ _ = QCube2.mk _ _ _; simp, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x,y,z,k,rfl,h1,h2⟩ ⟨x',y',z',k',rfl,h1',h2'⟩
        refine ⟨_,_,_, k+k', v3_add .., ?_, ?_⟩
        · obtain ⟨s,hs⟩ := h1; obtain ⟨t,ht⟩ := h1'; exact ⟨s+t, by linear_combination hs + ht⟩
        · obtain ⟨s,hs⟩ := h2; obtain ⟨t,ht⟩ := h2'; exact ⟨s+t, by linear_combination hs + ht⟩
      zero_mem' := ⟨0,0,0,0, by show QCube2.mk _ _ _ = QCube2.mk _ _ _; simp [v3], by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨x,y,z,k,rfl,h1,h2⟩
        refine ⟨_,_,_, -k, v3_neg .., ?_, ?_⟩
        · obtain ⟨s,hs⟩ := h1; exact ⟨-s, by linear_combination -hs⟩
        · obtain ⟨s,hs⟩ := h2; exact ⟨-s, by linear_combination -hs⟩ }
  have le : O ≤ S := by
    rw [h, Subring.closure_le]
    rintro w rfl
    exact ⟨a,b,c,1, rfl, by simp, by simp⟩
  obtain ⟨x,y,z,k,e,h1,h2⟩ := le (show v3 0 1 0 ∈ O from ⟨_,_,_,rfl⟩)
  obtain ⟨x',y',z',k',e',h1',h2'⟩ := le (show v3 0 0 1 ∈ O from ⟨_,_,_,rfl⟩)
  obtain ⟨rfl, rfl, rfl⟩ := v3_inj e
  obtain ⟨rfl, rfl, rfl⟩ := v3_inj e'
  have p : ∀ n : ℤ, (2:ℤ) ∣ n ↔ (n : ZMod 2) = 0 := fun n =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).symm
  rw [p] at h1 h2 h1' h2'
  push_cast at h1 h2 h1' h2'
  revert h1 h2 h1' h2'
  generalize (k : ZMod 2) = K1
  generalize (k' : ZMod 2) = K2
  generalize (b : ZMod 2) = B
  generalize (c : ZMod 2) = C
  revert K1 K2 B C
  decide

end OMA_H_S

open OMA.S_mo_177945 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_177945.main := by
  refine ⟨fun K _ _ hK => ⟨quadO K, quadL K hK⟩, finr, OMA_H_S.O, OMA_H_S.I, ?_, ?_, ?_, ?_, nonmono, ?_⟩
  · refine full 1 one_ne_zero _ 1 (by simp) (fun w => ?_)
    simp only [one_mul]; rfl
  · exact full 8 (by norm_num) _ 8 (by norm_num) (fun w => Iff.rfl)
  · rintro _ ⟨x,y,z,rfl⟩
    exact ⟨_,_,_,rfl⟩
  · have g1 : v3 (8*1) 0 0 ∈ OMA_H_S.I := ⟨1,0,0,rfl⟩
    have g2 : v3 (8*0) 1 0 ∈ OMA_H_S.I := ⟨0,1,0,rfl⟩
    have g3 : v3 (8*0) 0 1 ∈ OMA_H_S.I := ⟨0,0,1,rfl⟩
    ext w
    constructor
    · intro hw
      obtain ⟨x2, y2, z2, h2⟩ := hw _ g2
      obtain ⟨x3, y3, z3, h3⟩ := hw _ g3
      obtain ⟨w0, w1, w2⟩ := w
      have a2 := congrArg QCube2.c0 h2
      have b2 := congrArg QCube2.c1 h2
      have a3 := congrArg QCube2.c0 h3
      change w0 * ((8*0 : ℤ):ℚ) + 2 * w1 * (2 * ((0:ℤ):ℚ)) + 2 * w2 * (2 * ((1:ℤ):ℚ)) = ((8*x2 : ℤ):ℚ) at a2
      change w0 * (2 * ((1:ℤ):ℚ)) + w1 * ((8*0 : ℤ):ℚ) + 2 * w2 * (2 * ((0:ℤ):ℚ)) = 2 * (y2:ℚ) at b2
      change w0 * ((8*0 : ℤ):ℚ) + 2 * w1 * (2 * ((1:ℤ):ℚ)) + 2 * w2 * (2 * ((0:ℤ):ℚ)) = ((8*x3 : ℤ):ℚ) at a3
      push_cast at a2 b2 a3
      refine ⟨y2, x3, x2, ?_⟩
      show QCube2.mk _ _ _ = QCube2.mk _ _ _
      congr 1 <;> linarith
    · rintro ⟨p,q,r,rfl⟩ y ⟨i,j,k,rfl⟩
      rw [v3_mul]
      exact ⟨p*i + q*k + r*j, p*j + q*(8*i) + 4*r*k, p*k + 2*q*j + r*(8*i), by congr 1; ring⟩
  · intro J hJ
    let E : AddSubgroup QCube2 :=
      { carrier := {w | ∃ n : ℤ, w.c0 = 2 * n}
        add_mem' := by
          rintro u v ⟨n, hn⟩ ⟨m, hm⟩
          refine ⟨n+m, ?_⟩
          change u.c0 + v.c0 = _
          rw [hn, hm]; push_cast; ring
        zero_mem' := ⟨0, by change (0:ℚ) = _; simp⟩
        neg_mem' := by
          rintro u ⟨n, hn⟩
          refine ⟨-n, ?_⟩
          change -u.c0 = _
          rw [hn]; push_cast; ring }
    have le : fracMul OMA_H_S.I J ≤ E := by
      unfold fracMul
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have key : ∀ g ∈ OMA_H_S.I, g * y ∈ OMA_H_S.O := by
        intro g hg
        show g * y ∈ OMA_H_S.O.toAddSubgroup
        rw [← hJ]
        exact AddSubgroup.subset_closure ⟨g, hg, y, hy, rfl⟩
      obtain ⟨x2, y2, z2, h2⟩ := key (v3 (8*0) 1 0) ⟨0,1,0,rfl⟩
      obtain ⟨x3, y3, z3, h3⟩ := key (v3 (8*0) 0 1) ⟨0,0,1,rfl⟩
      obtain ⟨p, q, r, rfl⟩ := hx
      obtain ⟨w0, w1, w2⟩ := y
      have b2 := congrArg QCube2.c1 h2
      have c2 := congrArg QCube2.c2 h2
      have b3 := congrArg QCube2.c1 h3
      change ((8*0 : ℤ):ℚ) * w1 + (2 * ((1:ℤ):ℚ)) * w0 + 2 * (2 * ((0:ℤ):ℚ)) * w2 = 2 * (y2:ℚ) at b2
      change ((8*0 : ℤ):ℚ) * w2 + (2 * ((1:ℤ):ℚ)) * w1 + (2 * ((0:ℤ):ℚ)) * w0 = 2 * (z2:ℚ) at c2
      change ((8*0 : ℤ):ℚ) * w1 + (2 * ((0:ℤ):ℚ)) * w0 + 2 * (2 * ((1:ℤ):ℚ)) * w2 = 2 * (y3:ℚ) at b3
      push_cast at b2 c2 b3
      have e0 : w0 = y2 := by linarith
      have e1 : w1 = z2 := by linarith
      have e2 : w2 = y3 / 2 := by linarith
      refine ⟨4*p*y2 + q*y3 + 2*r*z2, ?_⟩
      change ((8*p : ℤ):ℚ) * w0 + 2 * (2 * (q:ℚ)) * w2 + 2 * (2 * (r:ℚ)) * w1 = _
      rw [e0, e1, e2]; push_cast; ring
    rw [hJ] at le
    obtain ⟨n, hn⟩ := le (show (1:QCube2) ∈ OMA_H_S.O.toAddSubgroup from OMA_H_S.O.one_mem)
    change (1:ℚ) = 2 * n at hn
    have : (1:ℤ) = 2 * n := by exact_mod_cast hn
    omega
