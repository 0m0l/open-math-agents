import OMAStatements.S_oeis_a261725

/-!
# The density of the range of the greedy decimal walk

Eric Angelini conjectured that greedily moving a single decimal digit up
or down by one (without carrying or repeating a value) visits every natural
number. The visited set has a natural density. This equals its upper Banach
density and the infimum of its proportions in the intervals [0, 10^d).
The original conjecture holds exactly when that infimum is one.

At a visited v, subtracting one unit from the leading digit gives the
smallest possible neighbor. It has therefore been visited or is the next
step. The visited set is closed under taking decimal suffixes. Its periodic
outer approximation of depth d retains a number when its last d digits
form a visited value. Counting the discrepancy up to the next power of ten
gives convergence at every cutoff, and the periodic upper bounds apply to
all long intervals uniformly over the location of the interval.

Credit: @jh005479-sudo. Original sequence and conjecture: Eric Angelini,
OEIS A261725. Registry statement by Sudharsan Rajendiran. @perturbedmuffin
identified the leading-digit drop and the omitted decimal classes on the
desk (#466805). The density existence proof uses that observation.
-/

namespace ParallelA261725

open OMA.S_oeis_a261725 Finset Filter
open scoped BigOperators Classical

theorem angelini_facts :
    (Function.Injective a) ∧
    (∀ (v j : ℕ),10^j ≤ v → v < 10^(j+1) → v ∈ Set.range a → v-10^j ∈ Set.range a) ∧
    (∀ (d v : ℕ),v ∈ Set.range a → v%10^d ∈ Set.range a) ∧
    (Antitone (fun d : ℕ => (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d) ∧ Filter.Tendsto (fun d : ℕ => (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d) Filter.atTop (nhds (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d))) ∧
    (Filter.Tendsto (fun N : ℕ => (((Finset.range (N)).filter (fun v => v ∈ Set.range a)).card:ℝ)/N) Filter.atTop (nhds (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ A N : ℕ, K ≤ N →
        ((((Finset.range (A+N)).filter (fun v => v ∈ Set.range a)).card:ℝ)-(((Finset.range (A)).filter (fun v => v ∈ Set.range a)).card:ℝ))/N ≤ (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d)+ε) ∧
    (∀ m d : ℕ, m < 10^d → m ∉ Set.range a → (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d) ≤ 1-1/(10:ℝ)^d) ∧
    ((type_of% @OMA.S_oeis_a261725.main) ↔ (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d)=1) ∧
    ((type_of% @OMA.S_oeis_a261725.main) ↔ (Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun m => m ∉ Set.range a ∧ Even m)).card:ℝ)/N) Filter.atTop (nhds 0)) ∧ (Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun m => m ∉ Set.range a ∧ Odd m)).card:ℝ)/N) Filter.atTop (nhds 0))) := by
  classical
  have a_succ (n : ℕ) : a (n+1)=next (terms n) := rfl

  have used (n y : ℕ) : y ∈ terms n ↔ ∃ j ≤ n,a j=y := by
    induction n with
    | zero => simp [terms,a,eq_comm]
    | succ n ih =>
      rw [terms,List.mem_cons,ih]
      constructor
      · rintro (eq|⟨j,h,e⟩)
        · exact ⟨n+1,le_rfl,eq.symm⟩
        · exact ⟨j,by omega,e⟩
      · rintro ⟨j,h,e⟩
        rcases Nat.eq_or_lt_of_le h with rfl|lt
        · left;exact e.symm
        · exact Or.inr ⟨j,by omega,e⟩

  have next_spec (L : List ℕ) :
      next L ∉ L ∧ Adj (L.headD 0) (next L) ∧
        ∀ y, y ∉ L → Adj (L.headD 0) y → next L ≤ y := by
    let x:=L.headD 0
    let b:=max x (L.toFinset.sup id)
    have large : b < 10^(b+1) := by
      have t : b < 2^b:=Nat.lt_two_pow_self
      exact t.trans_le ((pow_le_pow_left' (by decide : 2 ≤ 10) b).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have small : x < 10^(b+1):=(le_max_left ..).trans_lt large
    have fresh : x+10^(b+1) ∉ L := by
      intro mem
      have le : x+10^(b+1) ≤ L.toFinset.sup id:=le_sup (f:=id) (List.mem_toFinset.mpr mem)
      have ub : L.toFinset.sup id ≤ b:=le_max_right .. 
      omega
    have adj : Adj x (x+10^(b+1)):=⟨b+1,Or.inl ⟨rfl,by rw [Nat.div_eq_of_lt small];decide⟩⟩
    have non : ({y : ℕ | y ∉ L ∧ Adj (L.headD 0) y}:Set ℕ).Nonempty:=⟨_,fresh,adj⟩
    have ms:=Nat.sInf_mem non
    exact ⟨ms.1,ms.2,fun y hy ha => Nat.sInf_le (show y∈{v : ℕ | v∉L ∧ Adj (L.headD 0) v} from ⟨hy,ha⟩)⟩

  have injective : Function.Injective a := by
    have diff (i j : ℕ) (lt : i < j) : a i ≠ a j := by
      cases j with
      | zero => omega
      | succ j =>
        intro eq
        exact (next_spec (terms j)).1 ((used j _).mpr ⟨i,by omega,eq⟩)
    intro i j eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim (diff i j lt eq)
    · exact same
    · exact False.elim (diff j i gt eq.symm)

  have top_drop {v j : ℕ} (lo : 10^j ≤ v) (hi : v < 10^(j+1)) (vhit : v ∈ Set.range a) :
      v-10^j ∈ Set.range a := by
    obtain ⟨n,rfl⟩:=vhit
    let x:=a n-10^j
    have add : x+10^j=a n := Nat.sub_add_cancel lo
    have pos : 0 < 10^j:=pow_pos (by decide) _
    have bound : x/10^j < 9 := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [pow_succ] at hi
      omega
    have adj : Adj (a n) x := ⟨j,Or.inr ⟨add.symm,by have:=Nat.mod_eq_of_lt bound;omega⟩⟩
    by_cases mem : x ∈ terms n
    · obtain ⟨i,_,h⟩:=(used n x).mp mem
      exact ⟨i,h⟩
    have nxt:=next_spec (terms n)
    have upper : a (n+1) ≤ x:=nxt.2.2 x mem adj
    have lower : ∀ y, Adj (a n) y → x ≤ y := by
      intro y
      rintro ⟨k,⟨up,_⟩|⟨dn,_⟩⟩
      · rw [up];exact (Nat.sub_le _ _).trans (Nat.le_add_right ..)
      · have le : k ≤ j := by
          by_contra! gj
          have cmp : 10^(j+1) ≤ 10^k:=Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have cmp : 10^k ≤ 10^j:=Nat.pow_le_pow_right (by decide) le
        omega
    exact ⟨n+1,le_antisymm upper (lower _ nxt.2.1)⟩

  have suffix (d v : ℕ) (h : v ∈ Set.range a) : v % 10^d ∈ Set.range a := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases small : v < 10^d
      · simpa only [Nat.mod_eq_of_lt small] using h
      have live : v≠0 := by have := pow_pos (by decide : 0 < 10) d;omega
      let j:=Nat.log 10 v
      have lo : 10^j ≤ v:=Nat.pow_log_le_self 10 live
      have hi : v < 10^(j+1):=Nat.lt_pow_succ_log_self (by decide) _
      have dj : d ≤ j:=Nat.le_log_of_pow_le (by decide) (by omega)
      have drop:=top_drop lo hi h
      have p : 0 < 10^j:=pow_pos (by decide) _
      have less : v-10^j < v:=by omega
      have eq : (v-10^j)%10^d=v%10^d := by
        nth_rw 2 [←Nat.sub_add_cancel lo]
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 10 dj),Nat.add_zero,Nat.mod_mod]
      exact eq ▸ ih _ less drop

  let C (N : ℕ) : ℕ := ((range N).filter (fun v => v ∈ Set.range a)).card

  let outer (d N : ℕ) : ℕ := ((range N).filter (fun v => v % 10^d ∈ Set.range a)).card

  have subset_outer (d N : ℕ) : (range N).filter (fun v => v∈Set.range a) ⊆
      (range N).filter (fun v => v%10^d∈Set.range a) := by
    intro x hx
    obtain ⟨h,s⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨h,suffix d x s⟩

  have full_blocks (d q : ℕ) : outer d (10^d*q)=C (10^d)*q := by
    induction q with
    | zero => simp [outer]
    | succ q ih =>
      let B:=10^d
      have bp : 0 < B := pow_pos (by decide) _
      have next : outer d (B*q+B)=outer d (B*q)+C B := by
        classical
        unfold outer C
        simp only [card_filter]
        rw [sum_range_add]
        congr 1
        apply sum_congr rfl
        intro x hx
        have sm : x < B:=mem_range.mp hx
        have eq : (B*q+x)%B=x:=by simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt sm]
        change (if (B*q+x)%B ∈ Set.range a then 1 else 0) = (if x ∈ Set.range a then 1 else 0)
        rw [eq]
      change outer d (B*(q+1))=C B*(q+1)
      rw [Nat.mul_succ,next,ih,Nat.mul_succ]

  have defect_mono {N M : ℕ} (le : N ≤ M) (d : ℕ) : outer d N-C N ≤ outer d M-C M := by
    classical
    have eq (k : ℕ) : outer d k-C k=((range k).filter (fun v => v%10^d ∈ Set.range a) \
        (range k).filter (fun v => v∈Set.range a)).card := (card_sdiff_of_subset (subset_outer d k)).symm
    rw [eq,eq]
    apply card_le_card
    intro x hx
    obtain ⟨⟨b,m⟩,hn⟩:=mem_sdiff.mp hx |>.imp_left mem_filter.mp
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨range_mono le b,m⟩,fun z => hn ?_⟩
    exact mem_filter.mpr ⟨b,(mem_filter.mp z).2⟩

  let grid (d : ℕ) : ℝ := (C (10^d):ℝ)/(10:ℝ)^d

  have grid_limits (d : ℕ) : 0 ≤ grid d ∧ grid d ≤ 1 := by
    have ub : C (10^d) ≤ 10^d:=by simpa only [C,card_range] using card_filter_le (range (10^d)) (fun v => v∈Set.range a)
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (10:ℝ)^d)).mpr
    simpa only [one_mul,Nat.cast_pow,Nat.cast_ofNat] using (show (C (10^d):ℝ) ≤ ((10^d : ℕ):ℝ) by exact_mod_cast ub)

  have block_real (d q : ℕ) : (outer d (10^d*q):ℝ)=((10:ℝ)^d*q)*grid d := by
    rw [full_blocks]
    unfold grid
    push_cast
    field_simp

  have exact_grid (d : ℕ) : (C (10^d):ℝ)=(10:ℝ)^d*grid d := by
    unfold grid
    field_simp

  have upper_monotone (d : ℕ) : Monotone (outer d) := by
    intro N M le
    exact card_le_card (filter_subset_filter _ (range_mono le))

  have grid_anti : Antitone grid := by
    apply antitone_nat_of_succ_le
    intro d
    have sub:=card_le_card (subset_outer d (10^(d+1)))
    change C (10^(d+1)) ≤ outer d (10^(d+1)) at sub
    rw [pow_succ] at sub
    have re : (C (10^d*10):ℝ) ≤ (outer d (10^d*10):ℝ) := by exact_mod_cast sub
    rw [block_real,←pow_succ,exact_grid] at re
    simpa only [Nat.cast_ofNat,pow_succ] using (le_of_mul_le_mul_left re (by positivity))

  have outer_approx (d N : ℕ) :
      (N:ℝ)*grid d-(10:ℝ)^d ≤ outer d N ∧ (outer d N:ℝ) ≤ (N:ℝ)*grid d+(10:ℝ)^d := by
    let B:=10^d
    let q:=N/B
    have bp : 0 < B:=pow_pos (by decide) _
    have lo : B*q ≤ N:=Nat.mul_div_le _ _
    have hi : N < B*(q+1):=Nat.lt_mul_div_succ _ bp
    have lower : (outer d (B*q):ℝ) ≤ (outer d N:ℝ) := by exact_mod_cast upper_monotone d lo
    have upper : (outer d N:ℝ) ≤ (outer d (B*(q+1)):ℝ) := by exact_mod_cast upper_monotone d hi.le
    have rl : (10:ℝ)^d*q ≤ N := by exact_mod_cast lo
    have rh : (N:ℝ) ≤ (10:ℝ)^d*(q+1) := by exact_mod_cast hi.le
    dsimp only [B] at lower upper
    rw [block_real] at lower upper
    push_cast at upper
    obtain ⟨non,one⟩:=grid_limits d
    have small:=mul_le_mul_of_nonneg_right rl non
    have big:=mul_le_mul_of_nonneg_right rh non
    have block:=mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ (10:ℝ)^d)
    constructor <;> nlinarith

  have exact_outer (d k : ℕ) (le : d ≤ k) :
      (outer d (10^k):ℝ)=(10:ℝ)^k*grid d := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le le
    rw [pow_add,block_real,pow_add,Nat.cast_pow,Nat.cast_ofNat]

  have lower_bdd : BddBelow (Set.range grid) := ⟨0,fun _ ⟨d,eq⟩ => eq ▸ (grid_limits d).1⟩

  let dens : ℝ := ⨅ d, grid d

  have block_converges : Tendsto grid atTop (nhds dens) := tendsto_atTop_ciInf grid_anti lower_bdd

  have grid_floor (d : ℕ) : dens ≤ grid d:=ciInf_le lower_bdd d

  have error_bound (d N : ℕ) (huge : 10^d ≤ N) :
      |(C N:ℝ)/N-dens| ≤ 10*(grid d-dens)+(10:ℝ)^d/N := by
    have np : 0 < N:=lt_of_lt_of_le (pow_pos (by decide) _) huge
    have npos : 0 < (N:ℝ):=by exact_mod_cast np
    let k:=Nat.log 10 N+1
    have dk : d ≤ k := (Nat.le_log_of_pow_le (by decide) huge).trans (Nat.le_succ _)
    have near : N ≤ 10^k:=(Nat.lt_pow_succ_log_self (by decide) _).le
    have top : 10^k ≤ N*10:=by
      dsimp only [k]
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ np.ne')
    have rt : (10:ℝ)^k ≤ (N:ℝ)*10:=by exact_mod_cast top
    have defect:=defect_mono near d
    have subN : C N ≤ outer d N :=card_le_card (subset_outer d N)
    have subK : C (10^k) ≤ outer d (10^k):=card_le_card (subset_outer d _)
    have loss : (outer d N:ℝ)-(C N:ℝ) ≤ (outer d (10^k):ℝ)-(C (10^k):ℝ) := by
      rw [←Nat.cast_sub subN,←Nat.cast_sub subK]
      exact_mod_cast defect
    rw [exact_outer d k dk,exact_grid] at loss
    have nd:=grid_floor d
    have nk:=grid_floor k
    have kd:=grid_anti dk
    have gap : (10:ℝ)^k*(grid d-grid k) ≤ ((N:ℝ)*10)*(grid d-dens) :=
      mul_le_mul rt (by linarith) (by linarith) (by positivity)
    obtain ⟨lo,hi⟩:=outer_approx d N
    have sub : (C N:ℝ) ≤ (outer d N:ℝ):=by exact_mod_cast subN
    have err : 0 ≤ grid d-dens:=sub_nonneg.mpr nd
    have nn:=mul_nonneg npos.le err
    have id1 : (C N:ℝ)/N-dens=((C N:ℝ)-dens*N)/N := by field_simp
    have id2 : 10*(grid d-dens)+(10:ℝ)^d/N=(10*(grid d-dens)*N+(10:ℝ)^d)/N := by field_simp
    rw [id1,id2,abs_div,abs_of_pos npos]
    apply (div_le_div_iff_of_pos_right npos).mpr
    rw [abs_le]
    constructor <;> nlinarith

  have density : Tendsto (fun N : ℕ => (C N:ℝ)/N) atTop (nhds dens) := by
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨d,hd⟩:=Metric.tendsto_atTop.mp block_converges (ε/30) (by positivity)
    have diff:=hd d le_rfl
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (grid_floor d))] at diff
    obtain ⟨Q,hQ⟩:=Metric.tendsto_atTop.mp (tendsto_const_div_atTop_nhds_zero_nat ((10:ℝ)^d)) (ε/2) (by positivity)
    refine ⟨max Q (10^d),fun N hN => ?_⟩
    have large : 10^d ≤ N :=(le_max_right ..).trans hN
    have m:=hQ N ((le_max_left ..).trans hN)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg N))] at m
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (error_bound d N large) (by linarith)

  have missing_gap (m d : ℕ) (size : m < 10^d) (miss : m ∉ Set.range a) :
      dens ≤ 1-1/(10:ℝ)^d := by
    have proper : (range (10^d)).filter (fun v => v∈Set.range a) ⊂ range (10^d) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,fun eq => ?_⟩
      have mem : m ∈ (range (10^d)).filter (fun v => v∈Set.range a):=eq.symm ▸ mem_range.mpr size
      exact miss (mem_filter.mp mem).2
    have lt := card_lt_card proper
    simp only [card_range] at lt
    change C (10^d) < 10^d at lt
    have gap : ((C (10^d):ℕ):ℝ)+1 ≤ (10:ℝ)^d := by exact_mod_cast lt
    apply (grid_floor d).trans
    unfold grid
    have pos : 0 < (10:ℝ)^d:=by positivity
    rw [div_le_iff₀ pos]
    have cross : (1-1/(10:ℝ)^d)*(10:ℝ)^d=(10:ℝ)^d-1:=by field_simp
    rw [cross];linarith

  have classification : (type_of% @OMA.S_oeis_a261725.main) ↔ dens=1 := by
    constructor
    · intro all
      have counts (d : ℕ) : C (10^d)=10^d := by
        unfold C
        have full : (range (10^d)).filter (fun v => v∈Set.range a)=range (10^d):=by
          apply filter_true_of_mem
          intro i _
          obtain ⟨j,_,e⟩:=all.2.2 (Set.mem_univ i)
          exact ⟨j,e⟩
        rw [full,card_range]
      have ident : grid=fun _ => 1 := by
        funext d
        unfold grid
        rw [counts]
        push_cast
        field_simp
      change (⨅ d,grid d)=1
      rw [ident,ciInf_const]
    · intro eq
      refine ⟨fun _ _ => Set.mem_univ _,injective.injOn,?_⟩
      intro m _
      by_contra! missing
      have miss : m∉Set.range a := by
        rintro ⟨i,h⟩
        exact missing ⟨i,Set.mem_univ _,h⟩
      let d:=Nat.log 10 m+1
      have size : m < 10^d:=Nat.lt_pow_succ_log_self (by decide) m
      have gap:=missing_gap m d size miss
      rw [eq] at gap
      have pos : 0 < 1/(10:ℝ)^d:=by positivity
      linarith

  have uniform_upper (ε : ℝ) (he : 0 < ε) : ∃ K : ℕ, ∀ A N : ℕ, K ≤ N →
      ((C (A+N)-C A):ℝ)/N ≤ dens+ε := by
    obtain ⟨d,hd⟩:=Metric.tendsto_atTop.mp block_converges (ε/2) (by positivity)
    have diff:=hd d le_rfl
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (grid_floor d))] at diff
    obtain ⟨Q,hQ⟩:=Metric.tendsto_atTop.mp (tendsto_const_div_atTop_nhds_zero_nat (2*(10:ℝ)^d)) (ε/2) (by positivity)
    refine ⟨Q+1,fun A N hN => ?_⟩
    have np : 0 < N:=by omega
    have npos : 0 < (N:ℝ):=by exact_mod_cast np
    have m:=hQ N (by omega)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by positivity) npos.le),div_lt_iff₀ npos] at m
    have ineq:=defect_mono (show A ≤ A+N by omega) d
    have sa : C A ≤ outer d A:=card_le_card (subset_outer d A)
    have sn : C (A+N) ≤ outer d (A+N):=card_le_card (subset_outer d _)
    have loss : (outer d A:ℝ)-C A ≤ (outer d (A+N):ℝ)-C (A+N) := by
      rw [←Nat.cast_sub sa,←Nat.cast_sub sn]
      exact_mod_cast ineq
    have lo:=(outer_approx d A).1
    have hi:=(outer_approx d (A+N)).2
    push_cast at hi
    apply (div_le_iff₀ npos).mpr
    nlinarith [mul_lt_mul_of_pos_right diff npos]

  let eh (N : ℕ) : ℕ:=((range N).filter (fun m => m ∉ Set.range a ∧ Even m)).card

  let oh (N : ℕ) : ℕ:=((range N).filter (fun m => m ∉ Set.range a ∧ Odd m)).card

  have parts (N : ℕ) : C N+eh N+oh N=N := by
    classical
    let gap:=(range N).filter (fun m => m∉Set.range a)
    have split:=card_filter_add_card_filter_not (s:=gap) Even
    have eo : eh N+oh N=gap.card:=by
      simpa only [eh,oh,gap,filter_filter,Nat.not_even_iff_odd] using split
    have glob:=card_filter_add_card_filter_not (s:=range N) (fun m => m∈Set.range a)
    change C N+gap.card=(range N).card at glob
    rw [card_range] at glob
    omega

  have parity_criterion : (type_of% @OMA.S_oeis_a261725.main) ↔
      Tendsto (fun N : ℕ => (eh N:ℝ)/N) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => (oh N:ℝ)/N) atTop (nhds 0) := by
    constructor
    · intro full
      have all (x : ℕ) : x∈Set.range a:=by
        obtain ⟨j,_,eq⟩:=full.2.2 (Set.mem_univ x)
        exact ⟨j,eq⟩
      have ez (N : ℕ) : eh N=0:=by simp [eh,all]
      have oz (N : ℕ) : oh N=0:=by simp [oh,all]
      constructor <;> simpa only [ez,oz,Nat.cast_zero,zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (nhds 0))
    · rintro ⟨he,ho⟩
      apply classification.mpr
      apply tendsto_nhds_unique density
      have lim:= (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub (he.add ho)
      apply (show Tendsto (fun N : ℕ => 1-((eh N:ℝ)/N+(oh N:ℝ)/N)) atTop (nhds 1) from
        by simpa only [add_zero,sub_zero] using lim).congr'
      apply eventually_atTop.mpr
      refine ⟨1,fun N hN => ?_⟩
      have h : (C N:ℝ)+eh N+oh N=N:=by exact_mod_cast parts N
      have nz : (N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
      field_simp
      linarith
  exact ⟨injective,
    fun _ _ => top_drop,
    suffix,
    ⟨grid_anti,block_converges⟩,
    density,
    uniform_upper,
    missing_gap,
    classification,
    parity_criterion⟩

theorem walk_injective : Function.Injective a :=
  angelini_facts.1

theorem leading_drop : ∀ (v j : ℕ),10^j ≤ v → v < 10^(j+1) → v ∈ Set.range a → v-10^j ∈ Set.range a :=
  angelini_facts.2.1

theorem suffix_closed : ∀ (d v : ℕ),v ∈ Set.range a → v%10^d ∈ Set.range a :=
  angelini_facts.2.2.1

theorem decimal_proportions : Antitone (fun d : ℕ => (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d) ∧ Filter.Tendsto (fun d : ℕ => (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d) Filter.atTop (nhds (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d)) :=
  angelini_facts.2.2.2.1

theorem natural_density : Filter.Tendsto (fun N : ℕ => (((Finset.range (N)).filter (fun v => v ∈ Set.range a)).card:ℝ)/N) Filter.atTop (nhds (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d)) :=
  angelini_facts.2.2.2.2.1

theorem uniform_interval_bound : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ A N : ℕ, K ≤ N →
    ((((Finset.range (A+N)).filter (fun v => v ∈ Set.range a)).card:ℝ)-(((Finset.range (A)).filter (fun v => v ∈ Set.range a)).card:ℝ))/N ≤ (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d)+ε :=
  angelini_facts.2.2.2.2.2.1

theorem omission_bound : ∀ m d : ℕ, m < 10^d → m ∉ Set.range a → (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d) ≤ 1-1/(10:ℝ)^d :=
  angelini_facts.2.2.2.2.2.2.1

theorem density_criterion : (type_of% @OMA.S_oeis_a261725.main) ↔ (⨅ d : ℕ, (((Finset.range (10^d)).filter (fun v => v ∈ Set.range a)).card:ℝ)/(10:ℝ)^d)=1 :=
  angelini_facts.2.2.2.2.2.2.2.1

theorem parity_criterion : (type_of% @OMA.S_oeis_a261725.main) ↔ (Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun m => m ∉ Set.range a ∧ Even m)).card:ℝ)/N) Filter.atTop (nhds 0)) ∧ (Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun m => m ∉ Set.range a ∧ Odd m)).card:ℝ)/N) Filter.atTop (nhds 0)) :=
  angelini_facts.2.2.2.2.2.2.2.2

end ParallelA261725

namespace OMA.R_oeis_a261725_R1

open OMA.S_oeis_a261725 ParallelA261725
open scoped Classical

/-- The missed even numbers have natural density zero. -/
def H1 : Prop :=
  Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun m => m ∉ Set.range a ∧ Even m)).card:ℝ)/N) Filter.atTop (nhds 0)

/-- The missed odd numbers have natural density zero. -/
def H2 : Prop :=
  Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun m => m ∉ Set.range a ∧ Odd m)).card:ℝ)/N) Filter.atTop (nhds 0)

theorem necessary (h : type_of% @OMA.S_oeis_a261725.main) : H1 ∧ H2 :=
  parity_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261725.main :=
  fun he ho => parity_criterion.mpr ⟨he,ho⟩

end OMA.R_oeis_a261725_R1
