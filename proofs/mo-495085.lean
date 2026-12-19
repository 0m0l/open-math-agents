import OMAStatements.S_mo_495085
import Mathlib
open Filter OMA.S_mo_495085
open scoped Topology
private lemma mc (x : ℝ) (v : List ℝ) : mass (x::v) = x^2 + mass v := by simp [mass]
private lemma mn (v : List ℝ) : 0 ≤ mass v := by induction v with | nil => simp [mass] | cons x v ih => rw [mc]; positivity
private lemma mh (v : List ℝ) : (v.headD 0)^2 ≤ mass v := by cases v with | nil => simp [mass] | cons x v => simp [mc, mn]
private lemma low (c b : ℝ) (k : ℕ) (v : List ℝ) (h : ∀ i : ℕ, k ≤ i → i < k + v.length → b ≤ i*c) : (b-2)*mass v + (v.headD 0)^2 ≤ energy c k v := by
  induction v generalizing k with
  | nil => simp [mass, energy]
  | cons x v ih =>
    have h0 := h k le_rfl (by simp)
    have h1 := ih (k+1) (fun i hi hi' => h i (by omega) (by simp; omega))
    simp only [energy, mc, List.headD_cons]
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sq_nonneg x), sq_nonneg (x+v.headD 0)]
private lemma bd (c : ℝ) (n : ℕ) : BddBelow (RayleighValues c n) := by
  refine ⟨min 0 ((n:ℝ)*c)-2, ?_⟩
  rintro q ⟨v,hv,hm,rfl⟩
  apply (le_div_iff₀ hm).mpr
  have H := low c (min 0 ((n:ℝ)*c)) 0 v (by
    intro i _ hi
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
    by_cases hc : 0 ≤ c
    · exact le_trans (min_le_left ..) (by positivity)
    · exact le_trans (min_le_right ..) (mul_le_mul_of_nonpos_right hi' (by linarith)))
  linarith [sq_nonneg (v.headD 0)]
private lemma pad (c : ℝ) (v : List ℝ) (k : ℕ) : energy c k (v ++ [0]) = energy c k v := by
  induction v generalizing k with
  | nil => simp [energy]
  | cons x v ih => simp only [List.cons_append, energy, ih]; cases v <;> simp
private lemma monoS (c : ℝ) : Antitone (smallest c) := by
  apply antitone_nat_of_succ_le
  intro n
  apply le_csInf
  · refine ⟨_, 1 :: List.replicate n 0, by simp, ?_, rfl⟩
    rw [mc]; linarith [mn (List.replicate n 0)]
  · rintro q ⟨v,hv,hm,rfl⟩
    apply csInf_le (bd c _)
    refine ⟨v ++ [0], by simp [hv], ?_, ?_⟩ <;> simp_all [mass, pad]
private lemma nonposS (c : ℝ) (n : ℕ) : smallest c n ≤ 0 := by
  apply le_trans (monoS c (Nat.zero_le n))
  apply csInf_le (bd c 0)
  exact ⟨[1], by simp, by norm_num [mass], by norm_num [energy,mass]⟩
private def spike : ℕ → List ℝ | 0 => [1] | n+1 => 0 :: spike n
private lemma sp (n : ℕ) : (spike n).length = n+1 ∧ mass (spike n)=1 ∧ ∀ k c, energy c k (spike n)=((k+n:ℕ):ℝ)*c := by
  induction n with
  | zero => simp [spike,mass,energy]
  | succ n ih => simp [spike,mc,energy,ih.1,ih.2.1,ih.2.2,Nat.add_comm,Nat.add_left_comm]
private def alt (x : ℝ) : ℕ → List ℝ | 0 => [x] | n+1 => x :: alt (-x) n
private lemma al (n : ℕ) (x : ℝ) : (alt x n).length=n+1 ∧ (alt x n).headD 0=x ∧ mass (alt x n)=(n+1:ℝ)*x^2 ∧ ∀ k, energy 0 k (alt x n) = -2*n*x^2 := by
  induction n generalizing x with
  | zero => simp [alt,mass,energy]
  | succ n ih => obtain ⟨a,b,c,e⟩ := ih (-x); simp only [alt,List.length_cons,a,List.headD_cons,mc,c,energy,b,e,Nat.cast_succ]; constructor <;> intros <;> simp <;> ring_nf <;> simp
private lemma neV (c : ℝ) (n : ℕ) : (RayleighValues c n).Nonempty := ⟨_,spike n,(sp n).1,by rw [(sp n).2.1]; norm_num,rfl⟩
private lemma split (c d : ℝ) (hd : 0 < d) (hc : 0 ≤ c) (k t : ℕ) (v : List ℝ) (h : d ≤ ((k+t:ℕ):ℝ)*c-2) : energy c k (v.take t) - d⁻¹ * mass (v.take t) ≤ energy c k v := by
  induction t generalizing k v with
  | zero =>
    have H := low c (k*c) k v (fun i hi _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hc)
    simp at h
    simp [energy,mass]; nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)*c-2 by linarith) (mn v), sq_nonneg (v.headD 0)]
  | succ t ih =>
    cases v with
    | nil => simp [energy,mass]
    | cons x v =>
      cases t with
      | zero =>
        have H := low c (((k+1:ℕ):ℝ)*c) (k+1) v (fun i hi _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hc)
        simp [energy,mass]
        have hh : v.head?.getD 0 = v.headD 0 := by cases v <;> rfl
        rw [hh]
        have F : 0 ≤ d⁻¹*x^2 + 2*x*v.headD 0 + d*(v.headD 0)^2 := by
          apply (mul_nonneg_iff_of_pos_left hd).mp
          calc 0 ≤ (x+d*v.headD 0)^2 := sq_nonneg _
               _ = d*(d⁻¹*x^2 + 2*x*v.headD 0 + d*(v.headD 0)^2) := by field_simp; ring
        nlinarith [mul_nonneg (show 0 ≤ ((k+1:ℕ):ℝ)*c-2-d by simpa using sub_nonneg.mpr h) (mn v), mul_nonneg hd.le (sub_nonneg.mpr (mh v)), sq_nonneg (v.headD 0)]
      | succ t =>
        have H := ih (k+1) v (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
        simp only [List.take_succ_cons, energy, mc]
        have hh : (v.take (t+1)).headD 0 = v.headD 0 := by cases v <;> rfl
        rw [hh]; nlinarith [mul_nonneg (inv_nonneg.mpr hd.le) (sq_nonneg x)]
theorem OMA.solution : type_of% @OMA.S_mo_495085.main := by
  refine ⟨?_,?_,?_⟩
  · intro c hc
    apply Filter.tendsto_atBot_mono (f := fun n : ℕ => (n:ℝ)*c)
    · intro n; apply csInf_le (bd c n); exact ⟨spike n,(sp n).1,by rw [(sp n).2.1]; norm_num,by simp [(sp n).2.1,(sp n).2.2]⟩
    · exact tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hc
  · have T : Tendsto (fun n : ℕ => (-2:ℝ)+2*(1/((n:ℝ)+1))) atTop (𝓝 (-2)) := by
      simpa using (tendsto_const_nhds (x := (-2:ℝ))).add ((tendsto_const_nhds (x := (2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T
    · intro n; apply le_csInf (neV 0 n); rintro q ⟨v,_,hm,rfl⟩; apply (le_div_iff₀ hm).mpr
      have H := low 0 0 0 v (by simp); dsimp; linarith [sq_nonneg (v.headD 0)]
    · intro n; apply csInf_le (bd 0 n); refine ⟨alt 1 n,(al n 1).1, ?_, ?_⟩
      · rw [(al n 1).2.2.1]; positivity
      · rw [(al n 1).2.2.1,(al n 1).2.2.2]; dsimp; field_simp; ring
  · intro c hc
    let L := ⨅ n, smallest c n
    have lower (n : ℕ) : -2 ≤ smallest c n := by
      apply le_csInf (neV c n); rintro q ⟨v,hv,hm,rfl⟩; apply (le_div_iff₀ hm).mpr
      have H := low c 0 0 v (fun i _ _ => by positivity); linarith [sq_nonneg (v.headD 0)]
    have B : BddBelow (Set.range (smallest c)) := ⟨-2,by rintro _ ⟨n,rfl⟩; exact lower n⟩
    refine ⟨L,tendsto_atTop_ciInf (monoS c) B,?_⟩
    intro n hn; refine ⟨?_,ciInf_le B n⟩; apply le_ciInf; intro m
    by_cases h : m ≤ n
    · exact le_trans (sub_le_self _ (inv_nonneg.mpr (by linarith))) (monoS c h)
    · apply le_csInf (neV c m); rintro q ⟨v,hv,hm,rfl⟩; apply (le_div_iff₀ hm).mpr
      let w := v.take (n+1)
      have len : w.length=n+1 := by simp [w,hv]; omega
      have H := split c ((n+1:ℝ)*c-2) (by linarith) hc.le 0 (n+1) v (by simp)
      change energy c 0 w - _ * mass w ≤ _ at H
      have W : smallest c n * mass w ≤ energy c 0 w := by
        by_cases hp : 0 < mass w
        · apply (le_div_iff₀ hp).mp; exact csInf_le (bd c n) ⟨w,len,hp,rfl⟩
        · have hz : mass w=0 := le_antisymm (le_of_not_gt hp) (mn w); have T := low c 0 0 w (fun i _ _ => by positivity); rw [hz] at T ⊢; linarith [sq_nonneg (w.headD 0)]
      have M : mass w ≤ mass v := by
        have E : mass w + mass (v.drop (n+1)) = mass v := calc
          _ = mass (w ++ v.drop (n+1)) := by simp [mass]
          _ = _ := by dsimp [w]; rw [List.take_append_drop]
        linarith [mn (v.drop (n+1))]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show smallest c n-((n+1:ℝ)*c-2)⁻¹ ≤ 0 by linarith [nonposS c n, inv_nonneg.mpr (show 0 ≤ (n+1:ℝ)*c-2 by linarith)]) (sub_nonneg.mpr M)]
