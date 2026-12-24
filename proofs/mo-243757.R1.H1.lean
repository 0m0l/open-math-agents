import OMAReductions.R_mo_243757_R1

/-!
# Expected coordinate recovery time for sparse binary samples

Source: https://mathoverflow.net/questions/243757
Credit: @seionwon

For the full Hamming ball (including zero), let T be the number of iid
uniform draws needed to span the designated coordinate vector. For every
1 <= k <= n we prove (n+1)/2 <= E T <= n+(n/k)H_n. Projecting a
rank-r span onto independent coordinates bounds its intersection with
the Hamming ball by the ball volume in dimension r. A rank potential
telescopes to give the upper bound. Permutation symmetry gives the lower
bound. Together they imply the specified logarithmic-sparsity law.
-/

namespace OMA.SparseTime
open Finset OMA.S_mo_243757
open scoped BigOperators

noncomputable section

def support {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : Finset ι :=
  univ.filter fun i => v i ≠ 0

def volume (n k : ℕ) := ∑ j ∈ range (k+1), n.choose j

theorem ball_card' {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Fintype.card {v : ι → ZMod 2 // (support v).card ≤ k} = volume (Fintype.card ι) k := by
  classical
  let F := {s : Finset ι // s.card ≤ k}
  let e : {v : ι → ZMod 2 // (support v).card ≤ k} ≃ F :=
    { toFun := fun v => ⟨support v.1,v.2⟩
      invFun := fun s => ⟨fun i => if i∈s.1 then 1 else 0,by simpa [support] using s.2⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        have hi : v.val i=0 ∨ v.val i=1 := by
          generalize v.val i=a
          decide +revert
        rcases hi with h|h <;> simp [support,h]
      right_inv := by intro s;apply Subtype.ext;simp [support] }
  rw [Fintype.card_congr e]
  let S := (univ : Finset (Finset ι)).filter fun s => s.card ≤ k
  change Fintype.card F = _
  have eq : Fintype.card F = S.card := by
    simpa only [F,S] using (Fintype.card_subtype (p:=fun s : Finset ι => s.card ≤ k))
  rw [eq,card_eq_sum_card_fiberwise (f:=Finset.card) (t:=range (k+1)) (by
    intro s hs
    simpa [S,Nat.lt_succ_iff] using hs)]
  unfold volume
  apply sum_congr rfl
  intro j hj
  have jk : j≤k := Nat.le_of_lt_succ (mem_range.mp hj)
  have heq : (S.filter fun s => s.card=j) = (univ : Finset ι).powersetCard j := by
    ext s
    simp only [S,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    omega
  rw [heq,card_powersetCard,card_univ]

theorem ball_card (n k : ℕ) : (ball n k).card = volume n k := by
  classical
  simpa [ball,support,Fintype.card_subtype] using (ball_card' (ι:=Fin n) k)

theorem volume_pos (n k : ℕ) : 0<volume n k := by
  have z := Finset.single_le_sum (fun (j:ℕ) (_ : j∈range (k+1)) => Nat.zero_le (n.choose j))
    (show 0∈range (k+1) by simp)
  unfold volume
  rw [Nat.choose_zero_right] at z
  omega

theorem volume_succ_k (n k : ℕ) : volume n (k+1) = volume n k + n.choose (k+1) := by
  simp [volume,Finset.sum_range_succ]

theorem volume_succ (n k : ℕ) : volume (n+1) (k+1) = volume n (k+1) + volume n k := by
  unfold volume
  rw [Finset.sum_range_succ' _ (k+1)]
  simp only [Nat.choose_succ_succ,Finset.sum_add_distrib,Nat.choose_zero_right]
  rw [Finset.sum_range_succ' (fun j => n.choose j) (k+1)]
  simp only [Nat.choose_zero_right,Nat.succ_eq_add_one]
  omega

/-- Uniform in any dimension r<=n, including the saturated radius k>=r. -/
theorem volume_growth {n k : ℕ} (hk : 0<k) (hkn : k≤n) (r : ℕ) (hr : r<n) :
    (n+k)*volume r k ≤ n*volume (r+1) k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [volume_succ]
  have a := Nat.add_one_mul_choose_eq r l
  rw [Nat.choose_succ_succ] at a
  have b := Finset.single_le_sum (fun (j:ℕ) (_ : j∈range (l+1)) => Nat.zero_le (r.choose j))
    (show l∈range (l+1) by simp)
  change r.choose l ≤ volume r l at b
  by_cases h : l≤r
  · have z : r-l+(l+1)≤n := by omega
    have p := Nat.mul_le_mul_right (volume r l) z
    have q := Nat.mul_le_mul_right (r-l) b
    rw [volume_succ_k]
    have eq := congrArg (fun x : ℕ => x * r.choose l) (Nat.sub_add_cancel h)
    simp only [Nat.succ_eq_add_one] at *
    nlinarith
  · have z : r.choose (l+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [volume_succ_k,z,add_zero]
    nlinarith [Nat.mul_le_mul_right (volume r l) hkn]

theorem volume_ratio {n k : ℕ} (hk : 0<k) (hkn : k≤n) (r d : ℕ) (h : r+d≤n) :
    (volume r k : ℝ) * (1+(k:ℝ)/n)^d ≤ volume (r+d) k := by
  have hn : (0:ℝ)<n := by exact_mod_cast hk.trans_le hkn
  induction d with
  | zero => simp
  | succ d ih =>
    have step := volume_growth hk hkn (r+d) (by omega)
    have sr : ((n:ℝ)+k)*(volume (r+d) k:ℝ) ≤ (n:ℝ)*volume (r+d+1) k := by exact_mod_cast step
    have mult : (volume (r+d) k:ℝ)*(1+(k:ℝ)/n) ≤ (volume (r+d+1) k:ℝ) := by
      field_simp [hn.ne']
      linarith
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans mult

theorem volume_escape {n k r : ℕ} (hk : 0<k) (hkn : k≤n) (hr : r<n) :
    (volume r k:ℝ) * (1+((n-r:ℕ):ℝ)*k/n) ≤ volume n k := by
  have hn : (0:ℝ)<n := by exact_mod_cast hk.trans_le hkn
  have h := volume_ratio hk hkn r (n-r) (by omega)
  rw [Nat.add_sub_of_le hr.le] at h
  have b := one_add_mul_le_pow (a:=(k:ℝ)/n) (by linarith [show 0≤(k:ℝ)/n by positivity]) (n-r)
  calc
    _ = (volume r k:ℝ)*(1+((n-r:ℕ):ℝ)*(k/n)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left b (by positivity)).trans h

end
end OMA.SparseTime

namespace OMA.SparseTime
open Finset Set Submodule Module OMA.S_mo_243757
open scoped BigOperators
noncomputable section

abbrev K := ZMod 2

theorem weight_restrict {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ↪ ι) (v : ι → K) :
    (support (v ∘ e)).card ≤ (support v).card := by
  classical
  rw [← Finset.card_map (f:=e)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  simpa [support] using hj

def inside {n k : ℕ} (U : Submodule K (Vec n)) : Finset (ball n k) :=
  by classical exact Finset.univ.filter fun v => v.1 ∈ U

theorem information_bound {n k : ℕ} (U : Submodule K (Vec n)) :
    (inside (k:=k) U).card ≤ volume (finrank K U) k := by
  classical
  let coord (i : Fin n) : U →ₗ[K] K := (LinearMap.proj i).comp U.subtype
  have spans : span K (Set.range coord) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    have ex : ∃ i : Fin n, (x:Vec n) i ≠ 0 := by
      by_contra! h
      apply hx
      apply Subtype.ext
      exact funext h
    obtain ⟨i,hi⟩ := ex
    exact ⟨coord i,⟨i,rfl⟩,hi⟩
  obtain ⟨κ,a,ha,hspan,hlin⟩ := exists_linearIndependent' K coord
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have allspan : span K (Set.range (coord ∘ a)) = ⊤ := hspan.trans spans
  have dim : Fintype.card κ = finrank K U := by
    rw [← finrank_span_eq_card hlin,allspan,finrank_top,Subspace.dual_finrank_eq]
  let e : κ ↪ Fin n := ⟨a,ha⟩
  let proj (v : inside (k:=k) U) : {v : κ → K // (support v).card ≤ k} :=
    ⟨v.val.val ∘ e, (weight_restrict e v.val.val).trans ((Finset.mem_filter.mp v.val.property).2)⟩
  have inj : Function.Injective proj := by
    intro x y eq
    let X : U := ⟨x.val.val,(Finset.mem_filter.mp x.property).2⟩
    let Y : U := ⟨y.val.val,(Finset.mem_filter.mp y.property).2⟩
    have hy (i : κ) : (coord (a i)) X = (coord (a i)) Y := congrFun (congrArg Subtype.val eq) i
    have eval (l : U →ₗ[K] K) : l X = l Y := by
      have hm : l ∈ span K (Set.range (coord ∘ a)) := by rw [allspan];trivial
      induction hm using Submodule.span_induction with
      | mem l hl =>
        obtain ⟨i,rfl⟩ := hl
        exact hy i
      | zero => simp
      | add _ _ _ _ hx hy => simp [hx,hy]
      | smul _ _ _ hx => simp [hx]
    apply Subtype.ext
    apply Subtype.ext
    exact funext fun i => eval (coord i)
  have bound := Fintype.card_le_of_injective proj inj
  simpa only [Fintype.card_coe,ball_card',dim] using bound

end
end OMA.SparseTime

namespace OMA.SparseTime
open Finset Submodule Module OMA.S_mo_243757
open scoped BigOperators ENNReal
noncomputable section

abbrev Draw (n k : ℕ) := ↥(ball n k)
abbrev Sample (n k t : ℕ) := Fin t → Draw n k

instance drawNonempty (n k : ℕ) : Nonempty (Draw n k) := by
  have h := volume_pos n k
  rw [←ball_card] at h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp h
  exact ⟨⟨x,hx⟩⟩

def average {α : Type*} [Fintype α] (f : α → ℝ) := (∑ x, f x) / Fintype.card α

theorem avg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0≤f x) : 0≤average f := by
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (by positivity)

theorem avg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x,f x≤g x) :
    average f ≤ average g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem avg_add {α : Type*} [Fintype α] (f g : α→ℝ) :
    average (fun x => f x+g x)=average f+average g := by simp [average,Finset.sum_add_distrib,add_div]

theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c)=c := by
  simp [average,Fintype.card_ne_zero]

theorem avg_ite {α : Type*} [Fintype α] (P : α→Prop) [DecidablePred P] (c : ℝ) :
    average (fun x => if P x then c else 0) =
      (((Finset.univ : Finset α).filter P).card:ℝ)/Fintype.card α*c := by
  rw [average,← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

def space {n k t : ℕ} (f : Sample n k t) :=
  Submodule.span K (Set.range fun i => (f i : Vec n))

def extend {n k : ℕ} (U : Submodule K (Vec n)) (b : Draw n k) :=
  U ⊔ Submodule.span K {(b:Vec n)}

theorem space_cons {n k t : ℕ} (b : Draw n k) (f : Sample n k t) :
    space (Fin.cons (α:=fun _ : Fin (t+1) => Draw n k) b f) = extend (space f) b := by
  have es : Set.range (fun i => ((Fin.cons (α:=fun _ : Fin (t+1) => Draw n k) b f i : Draw n k):Vec n)) =
      {(b:Vec n)} ∪ Set.range (fun i => (f i:Vec n)) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inl (by simp)
      · exact Or.inr ⟨j,by simp⟩
    · rintro (hz|⟨j,rfl⟩)
      · exact ⟨0,by simpa using hz.symm⟩
      · exact ⟨j.succ,by simp⟩
  rw [space,es,Submodule.span_union,sup_comm]
  rfl

theorem sample_succ {n k t : ℕ} (g : Submodule K (Vec n)→ℝ) :
    average (fun f : Sample n k (t+1) => g (space f)) =
      average (fun f : Sample n k t => average (fun b : Draw n k => g (extend (space f) b))) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (t+1) => Draw n k)
  have h := e.sum_comp (fun f => g (space f))
  have H : (∑ f : Sample n k (t+1), g (space f)) =
      ∑ f : Sample n k t, ∑ b : Draw n k, g (extend (space f) b) := by
    rw [← h,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro b _
    change g (space (Fin.cons (α:=fun _ : Fin (t+1) => Draw n k) b f)) = _
    rw [space_cons]
  unfold average
  rw [H,← Finset.sum_div]
  simp only [Fintype.card_fun,Fintype.card_fin,pow_succ,Nat.cast_mul,Nat.cast_pow,mul_inv_rev,div_eq_mul_inv]
  ring

def mass {n : ℕ} (U : Submodule K (Vec n)) : ℝ :=
  by classical exact if target n∈U then 0 else 1

theorem failure_as_average (n k t : ℕ) :
    (failure n k t).toReal = average (fun f : Sample n k t => mass (space f)) := by
  classical
  have h : average (fun f : Sample n k t => mass (space f)) =
      average (fun f : Sample n k t => if target n ∉ space f then (1:ℝ) else 0) := by
    congr 1
    funext f
    by_cases h : target n ∈ space f <;> simp [mass,h]
  rw [h,avg_ite,mul_one]
  simp [space,OMA.S_mo_243757.failure,ENNReal.toReal_div,ENNReal.toReal_pow,K]
  rfl

theorem failure_finite (n k t : ℕ) : failure n k t ≠ ⊤ := by
  classical
  have b : (ball n k).card ≠ 0 := by rw [ball_card];exact (volume_pos n k).ne'
  unfold OMA.S_mo_243757.failure
  apply ENNReal.div_ne_top
  · simp
  · exact pow_ne_zero _ (by exact_mod_cast b)

end
end OMA.SparseTime

namespace OMA.SparseTime
open Finset Submodule Module OMA.S_mo_243757
open scoped BigOperators ENNReal

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
def credit (n k d : ℕ) : ℝ := d + (n:ℝ)/k * (harmonic d : ℚ)

theorem credit_nonneg (n k d : ℕ) : 0≤credit n k d := by
  have h : 0≤harmonic d := Finset.sum_nonneg fun i _ => by positivity
  unfold credit
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (by exact_mod_cast h))

theorem credit_step {n k d : ℕ} (_hk : 0<k) (hd : 0<d) :
    credit n k d - credit n k (d-1) = 1 + (n:ℝ)/(k*d) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold credit
  simp only [Nat.succ_sub_one,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def reserve {n : ℕ} (k : ℕ) (U : Submodule K (Vec n)) := credit n k (n-finrank K U)

theorem rank_top (n : ℕ) : finrank K (⊤ : Submodule K (Vec n)) = n := by
  simp [Vec]

theorem rank_lt {n : ℕ} (U : Submodule K (Vec n)) (h : U ≠⊤) : finrank K U < n := by
  calc
    _ < finrank K (⊤ : Submodule K (Vec n)) := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
    _ = _ := rank_top n

theorem reserve_gain {n k : ℕ} (hk : 0<k) (U : Submodule K (Vec n)) (hu : U≠⊤) (b : Draw n k) :
    reserve k U-reserve k (extend U b) = if (b:Vec n)∈U then 0
      else 1+(n:ℝ)/(k*((n-finrank K U:ℕ):ℝ)) := by
  classical
  by_cases hb : (b:Vec n)∈U
  · have he : extend U b=U := sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb))
    simp [hb,he]
  · rw [if_neg hb]
    have h := rank_lt U hu
    have he : finrank K (extend U b) = finrank K U + 1 := Submodule.finrank_sup_span_singleton hb
    unfold reserve
    rw [he,show n-(finrank K U+1) = n-finrank K U-1 by omega]
    exact credit_step hk (Nat.sub_pos_of_lt h)

theorem expected_drop {n k : ℕ} (hk : 0<k) (hkn : k≤n) (U : Submodule K (Vec n)) :
    mass U + average (fun b : Draw n k => reserve k (extend U b)) ≤ reserve k U := by
  classical
  by_cases hu : U=⊤
  · subst U
    simp [mass,extend,avg_const]
  have hr := rank_lt U hu
  set d := n-finrank K U
  have hd : 0<d := Nat.sub_pos_of_lt hr
  have hnR : (0:ℝ)<n := by exact_mod_cast hk.trans_le hkn
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  let A := Draw n k
  let I := inside (k:=k) U
  let O : Finset A := Finset.univ.filter fun b : A => (b:Vec n) ∉ U
  have count : I.card+O.card=Fintype.card A := by
    simpa only [I,O,inside,Finset.card_univ] using (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun b : A => (b:Vec n) ∈ U))
  have total : Fintype.card A = volume n k := by simp [A,Draw,ball_card]
  have e := volume_escape hk hkn hr
  change (volume (finrank K U) k:ℝ)*(1+(d:ℝ)*k/n)≤volume n k at e
  have ijs : (I.card:ℝ)≤volume (finrank K U) k := by exact_mod_cast information_bound U
  have cap := (mul_le_mul_of_nonneg_right ijs (show 0≤1+(d:ℝ)*k/n by positivity)).trans e
  have cnt : (I.card:ℝ)+O.card=Fintype.card A := by exact_mod_cast count
  have B : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  have rate : 1 ≤ (O.card:ℝ)/Fintype.card A*(1+(n:ℝ)/(k*d)) := by
    rw [←total] at cap
    field_simp [hnR.ne'] at cap
    field_simp [B.ne',hkR.ne',hdR.ne']
    nlinarith [congrArg (fun x : ℝ => x*((k:ℝ)*d)) cnt]
  have eq : average (fun b : A => reserve k U-reserve k (extend U b)) =
      (O.card:ℝ)/Fintype.card A*(1+(n:ℝ)/(k*d)) := by
    have h : (fun b : A => reserve k U-reserve k (extend U b)) =
        fun b : A => if (b:Vec n) ∉ U then 1+(n:ℝ)/(k*d) else 0 := by
      funext b
      rw [reserve_gain hk _ hu]
      by_cases h : (b:Vec n)∈U <;> simp [h,d]
    rw [h,avg_ite]
  have lin : average (fun b : A => reserve k U-reserve k (extend U b)) =
      reserve k U-average (fun b : A => reserve k (extend U b)) := by
    unfold average
    simp [Finset.sum_sub_distrib,sub_div,Fintype.card_ne_zero]
  have m : mass U≤1 := by unfold mass;split <;> norm_num
  linarith

theorem finite_budget {n k : ℕ} (hk : 0<k) (hkn : k≤n) (T : ℕ) :
    (∑ t ∈ Finset.range T, (failure n k t).toReal) +
      average (fun f : Sample n k T => reserve k (space f)) ≤ credit n k n := by
  induction T with
  | zero =>
    have z (f : Sample n k 0) : space f=⊥ := by simp [space]
    have H : (fun f : Sample n k 0 => reserve k (space f)) = fun _ : Sample n k 0 => credit n k n := by
      funext f
      rw [z f]
      simp [reserve]
    rw [H,avg_const]
    simp
  | succ t ih =>
    have step : average (fun f : Sample n k t => mass (space f)) +
        average (fun f : Sample n k (t+1) => reserve k (space f)) ≤
        average (fun f : Sample n k t => reserve k (space f)) := by
      rw [sample_succ,←avg_add]
      exact avg_mono fun f => expected_drop hk hkn (space f)
    rw [Finset.sum_range_succ,failure_as_average]
    linarith

theorem mean_upper {n k : ℕ} (hk : 0<k) (hkn : k≤n) :
    mean n k ≤ ENNReal.ofReal (credit n k n) := by
  unfold mean
  apply ENNReal.tsum_le_of_sum_range_le
  intro t
  have bd := finite_budget hk hkn t
  have res := avg_nonneg fun f : Sample n k t => credit_nonneg n k (n-finrank K (space f))
  have partialBound : ∑ j ∈ Finset.range t, (failure n k j).toReal ≤ credit n k n := by
    change 0≤average (fun f : Sample n k t => reserve k (space f)) at res
    linarith
  have eq : ENNReal.ofReal (∑ j ∈ Finset.range t, (failure n k j).toReal) =
      ∑ j ∈ Finset.range t, failure n k j := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => ENNReal.toReal_nonneg)]
    simp [ENNReal.ofReal_toReal,failure_finite]
  rw [←eq]
  exact ENNReal.ofReal_le_ofReal partialBound

end
end OMA.SparseTime

namespace OMA.SparseTime
open Finset Set Submodule Module OMA.S_mo_243757
open scoped BigOperators ENNReal
noncomputable section

def atom {n : ℕ} (i : Fin n) : Vec n := Pi.basisFun K (Fin n) i
def hit {n : ℕ} (i : Fin n) (U : Submodule K (Vec n)) : ℝ :=
  by classical exact if atom i ∈ U then 1 else 0

theorem covered_le {n k t : ℕ} (f : Sample n k t) :
    (∑ i : Fin n, hit i (space f)) ≤ t := by
  classical
  let C := (Finset.univ : Finset (Fin n)).filter fun i => atom i ∈ space f
  let h := (Pi.basisFun K (Fin n)).linearIndependent.comp (fun i : C => i.val) Subtype.val_injective
  have sub : span K (Set.range fun i : C => atom i.val) ≤ space f := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    exact (Finset.mem_filter.mp i.property).2
  have card : C.card ≤ finrank K (space f) := by
    have lin : LinearIndependent K (fun i : C => atom i.val) := h
    have b := Submodule.finrank_mono sub
    rwa [finrank_span_eq_card lin,Fintype.card_coe] at b
  have tbound : finrank K (space f) ≤ t := by
    let v : Fin t → Vec n := fun i => (f i).val
    change finrank K (span K (Set.range v)) ≤ t
    have bd := finrank_range_le_card (R:=K) (M:=Vec n) v
    change finrank K (span K (Set.range v)) ≤ Fintype.card (Fin t) at bd
    simpa only [Fintype.card_fin] using bd
  have count : (∑ i : Fin n, hit i (space f)) = (C.card : ℝ) := by
    unfold hit
    rw [← Finset.sum_filter]
    simp [C]
  rw [count]
  exact_mod_cast card.trans tbound

def permLin {n : ℕ} (s : Equiv.Perm (Fin n)) : Vec n ≃ₗ[K] Vec n where
  toFun v := v ∘ s.symm
  invFun v := v ∘ s
  left_inv v := by funext i;simp
  right_inv v := by funext i;simp
  map_add' a b := rfl
  map_smul' c a := rfl

theorem permLin_atom {n : ℕ} (s : Equiv.Perm (Fin n)) (i : Fin n) :
    permLin s (atom i) = atom (s i) := by
  funext j
  change (atom i) (s.symm j) = (atom (s i)) j
  by_cases h : j=s i
  · subst j;simp [atom]
  · have hj : s.symm j ≠ i := fun h' => h (by simp [←h'])
    simp [atom,h,hj]

def permDraw {n k : ℕ} (s : Equiv.Perm (Fin n)) : Draw n k ≃ Draw n k where
  toFun b := ⟨permLin s b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(weight_restrict s.symm.toEmbedding b.val).trans
    (Finset.mem_filter.mp b.property).2⟩⟩
  invFun b := ⟨permLin s.symm b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(weight_restrict s.toEmbedding b.val).trans
    (Finset.mem_filter.mp b.property).2⟩⟩
  left_inv v := by apply Subtype.ext;exact (permLin s).left_inv _
  right_inv v := by apply Subtype.ext;exact (permLin s).right_inv _

def permSample {n k t : ℕ} (s : Equiv.Perm (Fin n)) : Sample n k t ≃ Sample n k t :=
  Equiv.piCongrRight fun _ => permDraw s

theorem perm_space {n k t : ℕ} (s : Equiv.Perm (Fin n)) (f : Sample n k t) :
    space (permSample s f) = (space f).map (permLin s).toLinearMap := by
  rw [space,space,Submodule.map_span,←Set.range_comp]
  rfl

theorem perm_hit {n k t : ℕ} (s : Equiv.Perm (Fin n)) (i : Fin n) (f : Sample n k t) :
    hit (s i) (space (permSample s f)) = hit i (space f) := by
  classical
  unfold hit
  rw [perm_space,←permLin_atom s i]
  have iff : permLin s (atom i) ∈ (space f).map (permLin s).toLinearMap ↔ atom i∈space f := by
    constructor
    · rintro ⟨v,hv,he⟩
      exact (permLin s).injective he ▸ hv
    · intro h
      exact ⟨_,h,rfl⟩
  simp only [iff]

theorem fixed_hit {n k t : ℕ} (i j : Fin n) :
    average (fun f : Sample n k t => hit i (space f)) =
      average (fun f : Sample n k t => hit j (space f)) := by
  classical
  let s := Equiv.swap i j
  have h := (permSample (k:=k) (t:=t) s).sum_comp (fun f => hit (s i) (space f))
  simp only [perm_hit] at h
  simpa [average,s] using congrArg (fun z : ℝ => z/Fintype.card (Sample n k t)) h

theorem failure_linear {n k t : ℕ} (hn : 0<n) :
    (n:ℝ)-(t:ℝ) ≤ n * (failure n k t).toReal := by
  classical
  let i : Fin n := ⟨0,hn⟩
  have tar : target n = atom i := by
    funext j
    by_cases h : j=i
    · subst j;simp [target,atom,i]
    · have hj : j.val ≠ 0 := fun p => h (Fin.ext p)
      simp [target,atom,hj,h]
  have prob : (failure n k t).toReal = 1 - average (fun f : Sample n k t => hit i (space f)) := by
    rw [failure_as_average]
    have comp : (fun f : Sample n k t => mass (space f)) =
        fun f : Sample n k t => 1-hit i (space f) := by
      funext f
      by_cases h : atom i∈space f <;> simp [mass,hit,tar,h]
    rw [comp]
    have b : ball n k ≠ ∅ := Finset.card_pos.mp (by rw [ball_card];exact volume_pos n k) |>.ne_empty
    simp [average,Finset.sum_sub_distrib,sub_div,b]
  have co := avg_mono (fun f : Sample n k t => covered_le f)
  rw [avg_const] at co
  have eq : (n:ℝ)*average (fun f : Sample n k t => hit i (space f)) =
      average (fun f : Sample n k t => ∑ j : Fin n, hit j (space f)) := by
    calc
      _ = ∑ _j : Fin n, average (fun f : Sample n k t => hit i (space f)) := by simp
      _ = ∑ j : Fin n, average (fun f : Sample n k t => hit j (space f)) :=
        Finset.sum_congr rfl fun j _ => fixed_hit i j
      _ = _ := by unfold average;rw [←Finset.sum_div,Finset.sum_comm]
  rw [←eq] at co
  rw [prob]
  nlinarith

end
end OMA.SparseTime

namespace OMA.SparseTime
open Finset Filter Asymptotics OMA.S_mo_243757
open scoped BigOperators ENNReal Topology Asymptotics

theorem mean_finite {n k : ℕ} (hk : 0<k) (hkn : k≤n) : mean n k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mean_upper hk hkn)

theorem mean_lower {n k : ℕ} (hk : 0<k) (hkn : k≤n) :
    ((n:ℝ)+1)/2 ≤ (mean n k).toReal := by
  classical
  have hn : 0<n := hk.trans_le hkn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have bound := Finset.sum_le_sum (s:=Finset.range n) (fun (t:ℕ) _ => failure_linear (k:=k) (t:=t) hn)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at bound
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bound
  have sumId : (∑ t ∈ Finset.range n, (t:ℝ))*2 = (n:ℝ)*((n-1:ℕ):ℝ) := by
    have eq := congrArg (fun x : ℕ => (x:ℝ)) (Finset.sum_range_id_mul_two n)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] using eq
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at sumId
  have pref : ∑ t ∈ Finset.range n, failure n k t ≤ mean n k := by
    unfold mean
    exact ENNReal.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have fsum : (∑ t ∈ Finset.range n, failure n k t)≠⊤ :=
    ne_top_of_le_ne_top (mean_finite hk hkn) pref
  have re := (ENNReal.toReal_le_toReal fsum (mean_finite hk hkn)).mpr pref
  rw [ENNReal.toReal_sum (fun t _ => failure_finite n k t)] at re
  have b : (n:ℝ)*((n:ℝ)+1) ≤ (n:ℝ)*(2*∑ t ∈ Finset.range n, (failure n k t).toReal) := by
    nlinarith
  have b' := (mul_le_mul_iff_right₀ hnR).mp b
  linarith

theorem mean_theta (k : ℕ→ℕ)
    (hk : (fun n => (k n:ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n)) :
    (fun n => (mean n (k n)).toReal) =Θ[atTop] (fun n:ℕ => (n:ℝ)) := by
  obtain ⟨c,hc⟩ := isBigO_iff.mp hk.2
  have little : (fun n : ℕ => Real.log n) =o[atTop] (fun n : ℕ => (n:ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have size := (hk.1.trans_isLittleO little).bound (by norm_num : (0:ℝ)<1)
  have lg : ∀ᶠ n : ℕ in atTop, 1≤Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  have stage : ∀ᶠ n : ℕ in atTop, 0<k n ∧ k n ≤ n ∧ Real.log (n:ℝ) ≤ c*(k n:ℝ) := by
    filter_upwards [size,lg,hc] with n h1 h2 h3
    simp only [Real.norm_eq_abs,Nat.abs_cast,one_mul,abs_of_nonneg (by linarith : 0≤Real.log (n:ℝ))] at h1 h3
    have h0 : k n≠0 := by intro h;rw [h] at h3;norm_num at h3;linarith
    exact ⟨Nat.pos_of_ne_zero h0,by exact_mod_cast h1,h3⟩
  constructor
  · apply isBigO_iff.mpr
    refine ⟨2+c,?_⟩
    filter_upwards [stage] with n h
    obtain ⟨hp,hkn,hl⟩ := h
    have hpR : (0:ℝ)<k n := by exact_mod_cast hp
    have h1 : (1:ℝ) ≤ k n := by exact_mod_cast hp
    have hU := (ENNReal.toReal_le_toReal (mean_finite hp hkn) ENNReal.ofReal_ne_top).mpr (mean_upper hp hkn)
    rw [ENNReal.toReal_ofReal (credit_nonneg ..)] at hU
    have hh := harmonic_le_one_add_log n
    have hc' : (harmonic n : ℝ) ≤ (1+c)*(k n:ℝ) := by linarith
    have prod := mul_le_mul_of_nonneg_left hc' (show 0≤(n:ℝ)/k n by positivity)
    simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg ENNReal.toReal_nonneg]
    unfold credit at hU
    have H : (n:ℝ)/k n*((1+c)*(k n:ℝ))=(n:ℝ)*(1+c) := by field_simp
    rw [H] at prod
    linarith
  · apply isBigO_iff.mpr
    refine ⟨2,?_⟩
    filter_upwards [stage] with n h
    have bd := mean_lower h.1 h.2.1
    simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg ENNReal.toReal_nonneg]
    linarith

end OMA.SparseTime

theorem OMA.solution : OMA.R_mo_243757_R1.H1 := OMA.SparseTime.mean_theta
