import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H1_R1
import Mathlib

-- Parent proof proofs/CollatzConjecture.collatz_conjecture.R4.H1.lean by @jarrettbranch reused below
-- (OMA.solution renamed OMA.reusedParent); H1 is its d = 2 case on a subset.

-- Step CollatzConjecture.collatz_conjecture.R4.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R4
-- Credit: @jarrettbranch
-- Inlined: complete formalization of Tao (2019), Theorem 1.3, then the log-density corollary with f(N) = sqrt N.

section Tao_Statement
open CollatzConjecture Filter Topology
namespace TaoCollatz
noncomputable def colMin (N:ℕ):ℕ:=sInf (Set.range fun m:ℕ=>collatzStep^[m] N)
open Classical in
noncomputable def logSum (A:Set ℕ) (x:ℝ):ℝ :=
 ∑ N∈ Finset.Icc 1 ⌊x⌋₊,if N∈ A then (1:ℝ)/ N else 0
def HasLogDensityOne (A:Set ℕ):Prop :=
 Tendsto (fun x:ℝ=>logSum A x/ Real.log x) atTop (𝓝 1)
def TaoTheorem:Prop :=
  ∀ f:ℕ→ ℝ,Tendsto f atTop atTop →
    HasLogDensityOne {N:ℕ | 1≤ N∧(colMin N:ℝ) < f N}
end TaoCollatz
end Tao_Statement

section Tao_Syracuse
open CollatzConjecture
namespace TaoCollatz
def nu (N:ℕ):ℕ:=padicValNat 2 (3* N+1)
def syr (N:ℕ):ℕ:=(3* N+1)/2^ nu N
noncomputable def Zq0 (N:ℕ):ℕ:=sInf (Set.range fun n:ℕ=>syr^[n] N)
def Zqf (N:ℕ):ℕ:=N/2^ padicValNat 2 N
lemma Za1 (N:ℕ):3* N+1=2^ nu N* syr N :=
 (Nat.mul_div_cancel' (pow_padicValNat_dvd)).symm
lemma Zps (N:ℕ):Odd (syr N):=by
 rw [Nat.odd_iff,← Nat.two_dvd_ne_zero]
 intro h
 have h1:2^(nu N+1)∣3* N+1:=by
  rw [Za1 N,pow_succ]
  exact Nat.mul_dvd_mul_left _ h
 exact pow_succ_padicValNat_not_dvd (by omega) h1
lemma Zhh {N:ℕ} (hN:Odd N):1≤ nu N:=by
 have h2:2∣3* N+1:=by
  obtain ⟨k,rfl⟩:=hN; exact ⟨3* k+2,by ring⟩
 unfold nu
 exact one_le_padicValNat_of_dvd (by omega) h2
lemma Zd5 (N n:ℕ) (hN:Odd N):Odd (syr^[n] N):=by
 cases n with
 | zero=>simpa using hN
 | succ n=>rw [Function.iterate_succ_apply']; exact Zps _
lemma Zna (N n:ℕ):Zq0 N≤ syr^[n] N:=Nat.sInf_le ⟨n,rfl⟩
lemma Zdd (N:ℕ):∃ n,syr^[n] N= Zq0 N :=
 Nat.sInf_mem (s:=Set.range fun n:ℕ=>syr^[n] N) ⟨N,0,rfl⟩
lemma Zm2 (N m:ℕ):colMin N≤ collatzStep^[m] N:=Nat.sInf_le ⟨m,rfl⟩
lemma Zc6 (N:ℕ):∃ m,collatzStep^[m] N= colMin N :=
 Nat.sInf_mem (s:=Set.range fun m:ℕ=>collatzStep^[m] N) ⟨N,0,rfl⟩
lemma Ze0 (N:ℕ):Zq0 N≤ N:=Zna N 0
lemma Zdz {t:ℕ} (ht:Odd t):collatzStep t=3* t+1:=by
 simp [collatzStep,Nat.not_even_iff_odd.mpr ht]
lemma Zbr (u:ℕ):collatzStep (2* u)= u:=by
 simp [collatzStep]
lemma Zt (j u:ℕ):collatzStep^[j] (2^ j* u)= u:=by
 induction j generalizing u with
 | zero=>simp
 | succ j ih =>
   rw [Function.iterate_succ_apply,pow_succ,mul_comm (2^ j) 2,mul_assoc,
      Zbr,ih]
lemma Zam {s:ℕ} (hs:Odd s) (k:ℕ) :
   ∃ m,collatzStep^[m] s= syr^[k] s:=by
 induction k with
 | zero=>exact ⟨0,rfl⟩
 | succ k ih =>
   obtain ⟨m,hm⟩:=ih
   refine ⟨nu (syr^[k] s)+1+ m,?_⟩
   rw [Function.iterate_add_apply,Function.iterate_add_apply,hm,Function.iterate_one,
      Zdz (Zd5 s k hs),Za1,
      Zt,Function.iterate_succ_apply']
lemma Zy {s:ℕ} (hs:Odd s) (m:ℕ) :
    ∃ k,collatzStep^[m] s= syr^[k] s ∨
      ∃ j,1≤ j∧ collatzStep^[m] s=2^ j* syr (syr^[k] s):=by
  induction m with
  | zero=>exact ⟨0,Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨k,h | ⟨j,hj,h⟩⟩:=ih
    · refine ⟨k,Or.inr ⟨nu (syr^[k] s),Zhh (Zd5 s k hs),?_⟩⟩
      rw [Function.iterate_succ_apply',h,Zdz (Zd5 s k hs),
       Za1]
    · obtain ⟨j',rfl⟩:∃ j',j= j'+1:=⟨j-1,by omega⟩
      rw [Function.iterate_succ_apply',h,pow_succ,mul_comm (2^ j') 2,mul_assoc,
       Zbr]
      rcases Nat.eq_zero_or_pos j' with rfl | qp
      · exact ⟨k+1,Or.inl (by rw [Function.iterate_succ_apply']; simp)⟩
      · exact ⟨k,Or.inr ⟨j',qp,rfl⟩⟩
lemma Zs {s:ℕ} (hs:Odd s):colMin s= Zq0 s:=by
  apply le_antisymm
  · obtain ⟨k,hk⟩:=Zdd s
    obtain ⟨m,hm⟩:=Zam hs k
    rw [← hk,← hm]; exact Zm2 s m
  · obtain ⟨m,hm⟩:=Zc6 s
    rw [← hm]
    obtain ⟨k,h | ⟨j,_,h⟩⟩:=Zy hs m
    · rw [h]; exact Zna s k
    · rw [h]
      calc Zq0 s≤ syr^[k+1] s:=Zna s (k+1)
       _= syr (syr^[k] s):=Function.iterate_succ_apply' _ _ _
       _≤2^ j* syr (syr^[k] s):=Nat.le_mul_of_pos_left _ (by positivity)
lemma Zb2 {M:ℕ} (a:ℕ):colMin (2^ a* M)= colMin M:=by
  apply le_antisymm
  · obtain ⟨m,hm⟩:=Zc6 M
    rw [← hm]
    calc colMin (2^ a* M)≤ collatzStep^[m+ a] (2^ a* M):=Zm2 _ _
      _= collatzStep^[m] M:=by rw [Function.iterate_add_apply,Zt]
  · obtain ⟨m,hm⟩:=Zc6 (2^ a* M)
    rw [← hm]
    rcases lt_or_ge m a with h | h
    · obtain ⟨d,rfl⟩:∃ d,a= m+ d:=⟨a- m,by omega⟩
      have:collatzStep^[m] (2^(m+ d)* M)=2^ d* M:=by
       rw [pow_add,mul_assoc,Zt]
      rw [this]
      calc colMin M≤ M:=Zm2 M 0
       _≤2^ d* M:=Nat.le_mul_of_pos_left _ (by positivity)
    · obtain ⟨d,rfl⟩:∃ d,m= d+ a:=⟨m- a,by omega⟩
      rw [Function.iterate_add_apply,Zt]
      exact Zm2 _ _
lemma Zhz {N:ℕ} (hN:N≠0) :
  N=2^ padicValNat 2 N* Zqf N∧ Odd (Zqf N):=by
 have hd:2^ padicValNat 2 N∣ N:=pow_padicValNat_dvd
 have hN':N=2^ padicValNat 2 N* Zqf N:=(Nat.mul_div_cancel' hd).symm
 refine ⟨hN',?_⟩
 rw [Nat.odd_iff,← Nat.two_dvd_ne_zero]
 intro h
 have h1:2^(padicValNat 2 N+1)∣ N:=by
  have h3:2^(padicValNat 2 N+1)∣2^ padicValNat 2 N* Zqf N:=by
      rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h
  rwa [← hN'] at h3
 exact pow_succ_padicValNat_not_dvd hN h1
theorem Zp {N:ℕ} (hN:N≠0):colMin N= Zq0 (Zqf N):=by
 obtain ⟨h1,h2⟩:=Zhz hN
 conv_lhs=>rw [h1]
 rw [Zb2,Zs h2]
end TaoCollatz
end Tao_Syracuse

section Tao_Main
open CollatzConjecture Filter Topology
namespace TaoCollatz
def Zr6:Prop :=
  ∃ K c:ℝ,0 < c∧∀ N₀:ℝ,2≤ N₀→∀ x:ℝ,1≤ x →
    ∑ M∈(Finset.Icc 1 ⌊x⌋₊).filter (fun M=>Odd M∧ N₀ < (Zq0 M:ℝ)),(1:ℝ)/ M
      ≤ K* Real.log N₀^(-c)*(1+ Real.log x)
lemma Zj {ι α:Type*} [DecidableEq α] (s:Finset ι) (t:ι→ Finset α)
   (g:α→ ℝ) (hg:∀ a,0≤ g a) :
   ∑ a∈ s.biUnion t,g a≤∑ i∈ s,∑ a∈ t i,g a:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih =>
   rw [Finset.biUnion_insert,Finset.sum_insert hi]
   have h:=Finset.sum_union_inter (s₁:=t i) (s₂:=s.biUnion t) (f:=g)
   have h0:0≤∑ a∈ t i∩ s.biUnion t,g a:=Finset.sum_nonneg fun a _=>hg a
   linarith
lemma sum_Icc_inv_bounds {x:ℝ} (hx:1≤ x) :
  Real.log x≤∑ N∈ Finset.Icc 1 ⌊x⌋₊,(1:ℝ)/ N ∧
      ∑ N∈ Finset.Icc 1 ⌊x⌋₊,(1:ℝ)/ N≤1+ Real.log x:=by
 have hH:∑ N∈ Finset.Icc 1 ⌊x⌋₊,(1:ℝ)/ N=(harmonic ⌊x⌋₊:ℝ):=by
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]; simp [one_div]
 have hfl:(1:ℝ)≤⌊x⌋₊:=by
  have:1≤⌊x⌋₊:=Nat.one_le_floor_iff _ |>.mpr hx
  exact_mod_cast this
 rw [hH]
 constructor
 · calc Real.log x≤ Real.log ((⌊x⌋₊:ℝ)+1) :=
          Real.log_le_log (by linarith) (Nat.lt_floor_add_one x).le
      _≤ harmonic ⌊x⌋₊:=by exact_mod_cast log_add_one_le_harmonic ⌊x⌋₊
 · calc (harmonic ⌊x⌋₊:ℝ)≤1+ Real.log ⌊x⌋₊:=harmonic_le_one_add_log _
      _ ≤ 1 + Real.log x := by
          gcongr; exact Nat.floor_le (by linarith)
lemma Za9 (N₀ x:ℝ) (B:ℝ)
    (hB : ∑ M ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun M => Odd M ∧ N₀ < (Zq0 M : ℝ)),
      (1:ℝ)/ M≤ B) :
    ∑ N∈(Finset.Icc 1 ⌊x⌋₊).filter (fun N=>N₀ < (colMin N:ℝ)),(1:ℝ)/ N≤2* B:=by
  set S:=(Finset.Icc 1 ⌊x⌋₊).filter (fun M=>Odd M∧ N₀ < (Zq0 M:ℝ))
  have q5:0≤∑ M∈ S,(1:ℝ)/ M:=Finset.sum_nonneg fun _ _=>by positivity
  have q8 : (Finset.Icc 1 ⌊x⌋₊).filter (fun N => N₀ < (colMin N : ℝ)) ⊆
      (Finset.range (⌊x⌋₊+1)).biUnion (fun a=>S.image (fun M:ℕ=>(2^ a* M:ℕ))):=by
    intro N hN
    simp only [Finset.mem_filter,Finset.mem_Icc] at hN
    obtain ⟨⟨h1,h2⟩,h3⟩:=hN
    have hN0:N≠0:=by omega
    obtain ⟨qgq,qa3⟩:=Zhz hN0
    have qh:Zqf N≤ N:=Nat.div_le_self _ _
    have qd:0 < Zqf N:=qa3.pos
    have ha:padicValNat 2 N < ⌊x⌋₊+1:=by
      have:2^ padicValNat 2 N≤ N:=Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have:=(Nat.lt_two_pow_self (n:=padicValNat 2 N))
      omega
    simp only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]
    refine ⟨padicValNat 2 N,ha,Zqf N,?_,qgq.symm⟩
    simp only [S,Finset.mem_filter,Finset.mem_Icc]
    refine ⟨⟨qd,qh.trans h2⟩,qa3,?_⟩
    rwa [← Zp hN0]
  calc ∑ N ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun N => N₀ < (colMin N : ℝ)), (1 : ℝ) / N
      ≤ ∑ N ∈ (Finset.range (⌊x⌋₊ + 1)).biUnion (fun a => S.image (fun M : ℕ => (2 ^ a * M : ℕ))),
          (1:ℝ)/ N :=
        Finset.sum_le_sum_of_subset_of_nonneg q8 fun _ _ _=>by positivity
    _ ≤ ∑ a ∈ Finset.range (⌊x⌋₊ + 1), ∑ N ∈ S.image (fun M : ℕ => (2 ^ a * M : ℕ)), (1 : ℝ) / N :=
        Zj _ _ _ fun _=>by positivity
    _ = ∑ a ∈ Finset.range (⌊x⌋₊ + 1), (1 / 2 : ℝ) ^ a * ∑ M ∈ S, (1 : ℝ) / M := by
        refine Finset.sum_congr rfl fun a _=>?_
        rw [Finset.sum_image (fun M _ M' _ h => by
          simpa using (Nat.eq_of_mul_eq_mul_left (by positivity) h)),Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _=>?_
        push_cast; simp [div_eq_mul_inv,inv_pow,mul_comm]
    _ = (∑ a∈ Finset.range (⌊x⌋₊+1),(1/2:ℝ)^ a)*∑ M∈ S,(1:ℝ)/ M :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * B := by
        have:=sum_geometric_two_le (⌊x⌋₊+1)
        have hgeo0:0≤∑ a∈ Finset.range (⌊x⌋₊+1),(1/2:ℝ)^ a :=
          Finset.sum_nonneg fun _ _=>by positivity
        nlinarith
theorem Zbh (h : Zr6) : TaoTheorem := by
  classical
  obtain ⟨K,c,hc,hK⟩:=h
  intro f hf
  unfold HasLogDensityOne
  set H:ℝ→ ℝ:=fun x=>∑ N∈ Finset.Icc 1 ⌊x⌋₊,(1:ℝ)/ N
  set bad : ℝ → ℝ := fun x =>
    ∑ N∈(Finset.Icc 1 ⌊x⌋₊).filter (fun N=>¬ ((colMin N:ℝ) < f N)),(1:ℝ)/ N
  have qac : ∀ x : ℝ,
      logSum {N:ℕ | 1≤ N∧(colMin N:ℝ) < f N} x= H x- bad x:=by
    intro x
    simp only [H,bad,logSum]
    rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊)
      (fun N=>(colMin N:ℝ) < f N) (fun N:ℕ=>(1:ℝ)/ N)]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun N hN=>?_
    have h1:1≤ N:=(Finset.mem_Icc.mp hN).1
    by_cases h:(colMin N:ℝ) < f N <;> simp [h,h1]
  simp_rw [qac,sub_div]
  have qm:Tendsto Real.log atTop atTop:=Real.tendsto_log_atTop
  have hH : Tendsto (fun x => H x / Real.log x) atTop (𝓝 1) := by
    have Zst : Tendsto (fun x => 1 + 1 / Real.log x) atTop (𝓝 1) := by
      have:Tendsto (fun x=>1/ Real.log x) atTop (𝓝 0):=by
        exact qm.inv_tendsto_atTop.congr fun x=>by simp [one_div]
      simpa using this.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Zst ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx1:1≤ x:=le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hx
      have hl:1≤ Real.log x:=by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
      simp only [H]
      rw [le_div_iff₀ (by linarith)]
      simpa using (sum_Icc_inv_bounds hx1).1
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx1:1≤ x:=le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hx
      have hl:1≤ Real.log x:=by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
      simp only [H]
      rw [div_le_iff₀ (by linarith),add_mul,one_div,inv_mul_cancel₀ (by linarith)]
      linarith [(sum_Icc_inv_bounds hx1).2]
  have qo4 : Tendsto (fun x=>bad x/ Real.log x) atTop (𝓝 0):=by
    rw [tendsto_order]
    refine ⟨fun a ha=>?_,fun ε hε=>?_⟩
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      have:0≤ bad x:=Finset.sum_nonneg fun _ _=>by positivity
      exact lt_of_lt_of_le ha (div_nonneg this (Real.log_nonneg hx))
    ·
      have qgq:Tendsto (fun N₀:ℝ=>Real.log N₀^(-c)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hc).comp qm
      obtain ⟨N₀,qpw,hN₀⟩:=((eventually_ge_atTop (2:ℝ)).and
        (qgq.eventually (gt_mem_nhds (show (0:ℝ) < ε/(8*(|K| + 1)) by positivity)))).exists
      obtain ⟨M₁,hM₁⟩:=eventually_atTop.mp (hf.eventually (eventually_gt_atTop N₀))
      set δ:ℝ:=Real.log N₀^(-c)
      have hδ0:0≤ δ:=Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      have hKδ : 2 * (K * δ) ≤ ε / 4 := by
        have h1:K* δ ≤ |K| * δ:=mul_le_mul_of_nonneg_right (le_abs_self K) hδ0
        have h2:(|K| + 1)* δ≤ ε/8:=by
          rw [lt_div_iff₀ (by positivity)] at hN₀; nlinarith [abs_nonneg K]
        nlinarith [abs_nonneg K]
      have qdq : ∀ x : ℝ, 1 ≤ x → bad x ≤ M₁ + 2 * (K * δ * (1 + Real.log x)) := by
        intro x hx
        have q8 : (Finset.Icc 1 ⌊x⌋₊).filter (fun N => ¬ ((colMin N : ℝ) < f N)) ⊆
            Finset.Icc 1 M₁∪(Finset.Icc 1 ⌊x⌋₊).filter (fun N=>N₀ < (colMin N:ℝ)):=by
          intro N hN
          simp only [Finset.mem_filter,Finset.mem_Icc,not_lt] at hN
          simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_filter]
          by_cases hNM:N≤ M₁
          · exact Or.inl ⟨hN.1.1,hNM⟩
          · exact Or.inr ⟨hN.1,lt_of_lt_of_le (hM₁ N (by omega)) hN.2⟩
        calc bad x ≤ ∑ N ∈ Finset.Icc 1 M₁ ∪
              (Finset.Icc 1 ⌊x⌋₊).filter (fun N=>N₀ < (colMin N:ℝ)),(1:ℝ)/ N :=
              Finset.sum_le_sum_of_subset_of_nonneg q8 fun _ _ _=>by positivity
          _ ≤ ∑ N ∈ Finset.Icc 1 M₁, (1 : ℝ) / N +
              ∑ N∈(Finset.Icc 1 ⌊x⌋₊).filter (fun N=>N₀ < (colMin N:ℝ)),(1:ℝ)/ N:=by
              have:=Finset.sum_union_inter (s₁:=Finset.Icc 1 M₁)
                (s₂:=(Finset.Icc 1 ⌊x⌋₊).filter (fun N=>N₀ < (colMin N:ℝ)))
                (f:=fun N:ℕ=>(1:ℝ)/ N)
              have h0 : 0 ≤ ∑ N ∈ Finset.Icc 1 M₁ ∩
                  (Finset.Icc 1 ⌊x⌋₊).filter (fun N=>N₀ < (colMin N:ℝ)),(1:ℝ)/ N :=
                Finset.sum_nonneg fun _ _=>by positivity
              linarith
          _ ≤ M₁ + 2 * (K * δ * (1 + Real.log x)) := by
              gcongr
              · calc ∑ N ∈ Finset.Icc 1 M₁, (1 : ℝ) / N ≤ ∑ N ∈ Finset.Icc 1 M₁, (1 : ℝ) :=
                    Finset.sum_le_sum fun N hN=>by
                      have:(1:ℝ)≤ N:=by exact_mod_cast (Finset.mem_Icc.mp hN).1
                      rw [div_le_one (by linarith)]; exact this
                  _= M₁:=by simp
              · exact Za9 N₀ x _ (hK N₀ qpw x hx)
      have hl1:Tendsto (fun x=>((M₁:ℝ)+2*(K* δ))/ Real.log x) atTop (𝓝 0) :=
        qm.const_div_atTop _ |>.congr fun _=>rfl
      filter_upwards [eventually_ge_atTop (Real.exp 1),
        hl1.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with x hx hx2
      have hx1:1≤ x:=le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hx
      have hl:1≤ Real.log x:=by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
      have hb:=qdq x hx1
      rw [div_lt_iff₀ (by linarith)]
      rw [div_lt_iff₀ (by linarith)] at hx2
      nlinarith
  simpa using hH.sub qo4
end TaoCollatz
end Tao_Main

section Tao_FirstPassage
open Filter Topology
namespace TaoCollatz
noncomputable def Zr9:ℝ:=1.001
lemma Zh9:1 < Zr9:=by norm_num [Zr9]
lemma Zmv:0 < Zr9:=by norm_num [Zr9]
def Zri (x:ℝ) (N:ℕ):Prop:=∃ n,(syr^[n] N:ℝ)≤ x
open Classical in
noncomputable def Zs8 (x:ℝ) (N:ℕ):ℕ :=
 if h:Zri x N then syr^[Nat.find h] N else 1
noncomputable def Zjk (y:ℝ):Finset ℕ :=
 (Finset.Icc ⌈y⌉₊ ⌊y^ Zr9⌋₊).filter Odd
open Classical in
noncomputable def Zqc (R:Finset ℕ) (P:ℕ→ Prop):ℝ :=
 (∑ N∈ R,if P N then (1:ℝ)/ N else 0)/∑ N∈ R,(1:ℝ)/ N
section Zqc
variable (R:Finset ℕ)
lemma Zjy:0≤∑ N∈ R,(1:ℝ)/ N:=Finset.sum_nonneg fun _ _=>by positivity
open Classical in
lemma Zl9 (P:ℕ→ Prop):0≤∑ N∈ R,if P N then (1:ℝ)/ N else 0 :=
 Finset.sum_nonneg fun _ _=>by split_ifs <;> positivity
open Classical in
lemma Zrf (P:ℕ→ Prop) :
  (∑ N∈ R,if P N then (1:ℝ)/ N else 0)≤∑ N∈ R,(1:ℝ)/ N :=
 Finset.sum_le_sum fun _ _=>by split_ifs <;> first | exact le_rfl | positivity
lemma Ze5 (P:ℕ→ Prop):0≤ Zqc R P :=
 div_nonneg (Zl9 R P) (Zjy R)
lemma Zfa (P:ℕ→ Prop):Zqc R P≤1:=by
 classical
 unfold Zqc
 rcases (Zjy R).eq_or_lt with h | h
 · rw [← h]; simp
 · rw [div_le_one h]; exact Zrf R P
lemma Zio {P Q:ℕ→ Prop} (h:∀ N∈ R,P N→ Q N):Zqc R P≤ Zqc R Q:=by
 classical
 unfold Zqc
 refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun N hN=>?_) (Zjy R)
 by_cases hP:P N
 · simp [hP,h N hN hP]
 · simp only [hP,if_false]; split_ifs <;> positivity
lemma Ze1 (P Q:ℕ→ Prop) :
  Zqc R P≤ Zqc R (fun N=>P N∧ Q N)+ Zqc R (fun N=>¬ Q N):=by
 classical
 unfold Zqc
 rw [← add_div,← Finset.sum_add_distrib]
 refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun N _=>?_) (Zjy R)
 by_cases hP:P N <;> by_cases hQ:Q N <;> simp [hP,hQ]
lemma Zeg (P:ℕ→ Prop) (h:∑ N∈ R,(1:ℝ)/ N≠0) :
  Zqc R P+ Zqc R (fun N=>¬ P N)=1:=by
 classical
 unfold Zqc
 rw [← add_div,← Finset.sum_add_distrib,div_eq_one_iff_eq h]
 refine Finset.sum_congr rfl fun N _=>?_
 by_cases hP:P N <;> simp [hP]
lemma Zby (P:ℕ→ Prop) :
  Zqc R P+ Zqc R (fun N=>¬ P N)≤1:=by
 by_cases h:∑ N∈ R,(1:ℝ)/ N=0
 · unfold Zqc; rw [h]; simp
 · rw [Zeg R P h]
open Classical in
lemma Zq2 (P:ℕ→ Prop) :
   (∑ N∈ R,if P N then (1:ℝ)/ N else 0)= Zqc R P*∑ N∈ R,(1:ℝ)/ N:=by
 by_cases h:∑ N∈ R,(1:ℝ)/ N=0
 · rw [h,mul_zero]
   exact le_antisymm (h ▸ Zrf R P) (Zl9 R P)
 · unfold Zqc
   rw [div_mul_cancel₀ _ h]
end Zqc
lemma Zk (M k:ℕ):Zq0 M≤ Zq0 (syr^[k] M):=by
 obtain ⟨n,hn⟩:=Zdd (syr^[k] M)
 rw [← hn,← Function.iterate_add_apply]
 exact Zna _ _
lemma Zm9 {x:ℝ} {N:ℕ} (h:Zri x N) :
  ∃ T,Zs8 x N= syr^[T] N∧(syr^[T] N:ℝ)≤ x∧∀ n < T,x < syr^[n] N:=by
 classical
 refine ⟨Nat.find h,by simp [Zs8,h],Nat.find_spec h,fun n hn=>?_⟩
 exact lt_of_not_ge (Nat.find_min h hn)
lemma Zp2 {x:ℝ} {N:ℕ} (h:Zri x N):(Zs8 x N:ℝ)≤ x:=by
 obtain ⟨T,h1,h2, -⟩:=Zm9 h
 rw [h1]; exact h2
lemma Zai {x:ℝ} {N:ℕ} (h:Zri x N) :
  Zq0 N≤ Zq0 (Zs8 x N):=by
 obtain ⟨T,h1, -, -⟩:=Zm9 h
 rw [h1]; exact Zk N T
lemma Zkr {x x':ℝ} (hxx:x≤ x') {N:ℕ} (h:Zri x N) :
  Zri x' N∧ Zq0 (Zs8 x' N)≤ Zq0 (Zs8 x N):=by
 obtain ⟨T,h1,h2, -⟩:=Zm9 h
 have h':Zri x' N:=⟨T,h2.trans hxx⟩
 refine ⟨h',?_⟩
 obtain ⟨T',h1', -,h3'⟩:=Zm9 h'
 have hT:T'≤ T:=by
  by_contra hc
  have:=h3' T (by omega)
  linarith
 rw [h1,h1']
 obtain ⟨d,rfl⟩:∃ d,T= d+ T':=⟨T- T',by omega⟩
 rw [Function.iterate_add_apply]
 exact Zk _ _
end TaoCollatz
end Tao_FirstPassage

section Tao_Reduction3
open Filter Topology
namespace TaoCollatz
def Zqj:Prop :=
  ∃ c C x₀:ℝ,0 < c∧∀ x:ℝ,x₀≤ x →
    Zqc (Zjk (x^ Zr9)) (fun N=>¬ Zri x N)≤ C* x^(-c) ∧
    Zqc (Zjk (x^(Zr9^2))) (fun N=>¬ Zri x N)≤ C* x^(-c) ∧
    ∀ E:Set ℕ,|Zqc (Zjk (x^ Zr9)) (fun N=>Zs8 x N∈ E) -
      Zqc (Zjk (x^(Zr9^2))) (fun N=>Zs8 x N∈ E)| ≤ C* Real.log x^(-c)
noncomputable def Zo3 (w x:ℝ):ℝ :=
 Zqc (Zjk (x^ Zr9)) (fun N=>Zri x N∧(Zq0 (Zs8 x N):ℝ)≤ w)
lemma Zdi {x:ℝ} (hx:0≤ x):(x^ Zr9)^ Zr9= x^(Zr9^2):=by
 rw [← Real.rpow_mul hx,sq]
lemma Zb6 {x:ℝ} (hx:1≤ x):x≤ x^ Zr9:=by
 simpa using Real.rpow_le_rpow_of_exponent_le hx Zh9.le
lemma Zhe {c C x:ℝ} (hx:1≤ x) (w:ℝ)
  (h2:Zqc (Zjk (x^(Zr9^2))) (fun N=>¬ Zri x N)≤ C* x^(-c))
  (h3:∀ E:Set ℕ,|Zqc (Zjk (x^ Zr9)) (fun N=>Zs8 x N∈ E) -
      Zqc (Zjk (x^(Zr9^2))) (fun N=>Zs8 x N∈ E)| ≤ C* Real.log x^(-c)) :
  Zo3 w x-(C* Real.log x^(-c)+ C* x^(-c))≤ Zo3 w (x^ Zr9):=by
 set E:Set ℕ:={M | (Zq0 M:ℝ)≤ w} with hEdef
 have hE:=(abs_le.mp (h3 E)).2
 have qp6:x≤ x^ Zr9:=Zb6 hx
 have ha:Zo3 w x≤ Zqc (Zjk (x^ Zr9)) (fun N=>Zs8 x N∈ E) :=
  Zio _ fun N _ h=>h.2
 have hb:=Ze1 (Zjk (x^(Zr9^2))) (fun N=>Zs8 x N∈ E) (Zri x)
 have hc:Zqc (Zjk (x^(Zr9^2))) (fun N=>Zs8 x N∈ E∧ Zri x N) ≤
      Zo3 w (x^ Zr9):=by
  unfold Zo3
  rw [Zdi (by linarith)]
  refine Zio _ fun N _ h=>?_
  obtain ⟨hp,hm⟩:=Zkr qp6 h.2
  refine ⟨hp,le_trans ?_ h.1⟩
  exact_mod_cast hm
 linarith
lemma Zha {w x:ℝ} (hxw:x≤ w)
  (qs:∑ N∈ Zjk (x^ Zr9),(1:ℝ)/ N≠0) :
  1- Zqc (Zjk (x^ Zr9)) (fun N=>¬ Zri x N)≤ Zo3 w x:=by
 have h1:=Zeg (Zjk (x^ Zr9)) (Zri x) qs
 have h2:Zqc (Zjk (x^ Zr9)) (Zri x)≤ Zo3 w x:=by
  refine Zio _ fun N _ h=>⟨h,?_⟩
  have:=Zp2 h
  have h':(Zq0 (Zs8 x N):ℝ)≤ Zs8 x N:=by exact_mod_cast Ze0 _
  linarith
 linarith
lemma Zbb {x:ℝ} (hx:0≤ x) (j:ℕ) :
  x^(Zr9^(j+1))=(x^(Zr9^ j))^ Zr9:=by
 rw [← Real.rpow_mul hx,pow_succ]
lemma Zcd {x:ℝ} (hx:1≤ x) (j:ℕ):x≤ x^(Zr9^ j):=by
 simpa using Real.rpow_le_rpow_of_exponent_le hx (one_le_pow₀ Zh9.le)
lemma Zg1 {c C x₀ x:ℝ} (qu:x₀≤ x) (hx:1≤ x) (w:ℝ)
    (hyp : ∀ y : ℝ, x₀ ≤ y →
      Zqc (Zjk (y^(Zr9^2))) (fun N=>¬ Zri y N)≤ C* y^(-c) ∧
      ∀ E : Set ℕ, |Zqc (Zjk (y ^ Zr9)) (fun N => Zs8 y N ∈ E) -
        Zqc (Zjk (y ^ (Zr9 ^ 2))) (fun N => Zs8 y N ∈ E)| ≤
          C* Real.log y^(-c))
    (J:ℕ) :
    Zo3 w x - ∑ j ∈ Finset.range J,
      (C* Real.log (x^(Zr9^ j))^(-c)+ C*(x^(Zr9^ j))^(-c)) ≤
      Zo3 w (x^(Zr9^ J)):=by
  induction J with
  | zero=>simp
  | succ J ih =>
    rw [Finset.sum_range_succ,Zbb (by linarith)]
    have hy:x≤ x^(Zr9^ J):=Zcd hx J
    obtain ⟨h2,h3⟩:=hyp _ (qu.trans hy)
    have:=Zhe (hx.trans hy) w h2 h3
    linarith
lemma Zl {y c:ℝ} (hy:1 < y) (hc:0≤ c) :
  y^(-c)≤ Real.log y^(-c):=by
 have hl:0 < Real.log y:=Real.log_pos hy
 have hl2:Real.log y≤ y:=by linarith [Real.log_le_sub_one_of_pos (by linarith:0 < y)]
 exact Real.rpow_le_rpow_of_nonpos hl hl2 (by linarith)
lemma Zag {x c:ℝ} (hx:1 < x) (j:ℕ) :
  Real.log (x^(Zr9^ j))^(-c)=(Zr9^(-c))^ j* Real.log x^(-c):=by
 have hl:0 < Real.log x:=Real.log_pos hx
 rw [Real.log_rpow (by linarith),Real.mul_rpow (pow_nonneg Zmv.le j) hl.le]
 congr 1
 rw [← Real.rpow_natCast Zr9 j,← Real.rpow_mul Zmv.le,mul_comm,
  Real.rpow_mul Zmv.le,Real.rpow_natCast]
lemma Zk5 {c C x:ℝ} (hc:0 < c) (hC:0≤ C) (hx:1 < x) (J:ℕ) :
    ∑ j ∈ Finset.range J,
      (C* Real.log (x^(Zr9^ j))^(-c)+ C*(x^(Zr9^ j))^(-c)) ≤
      2* C/(1- Zr9^(-c))* Real.log x^(-c):=by
  set r:=Zr9^(-c) with hr
  have hr1:r < 1:=Real.rpow_lt_one_of_one_lt_of_neg Zh9 (by linarith)
  have hr0:0≤ r:=Real.rpow_nonneg Zmv.le _
  have hL:0≤ Real.log x^(-c):=Real.rpow_nonneg (Real.log_pos hx).le _
  have qj : ∀ j ∈ Finset.range J,
      C * Real.log (x ^ (Zr9 ^ j)) ^ (-c) + C * (x ^ (Zr9 ^ j)) ^ (-c) ≤
        2* C* Real.log x^(-c)* r^ j:=by
    intro j _
    have hy:1 < x^(Zr9^ j) :=
      lt_of_lt_of_le hx (Zcd hx.le j)
    have h1:=Zl hy hc.le
    rw [Zag hx] at h1 ⊢
    have:C*(x^(Zr9^ j))^(-c)≤ C*(r^ j* Real.log x^(-c)) :=
      mul_le_mul_of_nonneg_left h1 hC
    nlinarith
  calc _ ≤ ∑ j ∈ Finset.range J, 2 * C * Real.log x ^ (-c) * r ^ j := Finset.sum_le_sum qj
    _=2* C* Real.log x^(-c)*∑ j∈ Finset.range J,r^ j:=by rw [Finset.mul_sum]
    _ ≤ 2 * C * Real.log x ^ (-c) * (1 / (1 - r)) := by
        gcongr
        rw [geom_sum_eq hr1.ne]
        have e:(r^ J-1)/(r-1)=(1- r^ J)/(1- r):=by
          rw [← neg_sub,← neg_sub 1 r,neg_div_neg_eq]
        rw [e]
        have:0≤ r^ J:=pow_nonneg hr0 J
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    _=2* C/(1- r)* Real.log x^(-c):=by ring
lemma Zfq {a b:ℕ} (ha:1≤ a) (hab:a≤ b) :
  ∑ N∈ Finset.Icc a b,(1:ℝ)/ N≤1+ Real.log b- Real.log a:=by
 have qh3:=Finset.sum_Ico_consecutive (fun N:ℕ=>(1:ℝ)/ N) ha (Nat.le_succ_of_le hab)
 have e1:Finset.Ico 1 (b+1)= Finset.Icc 1 b:=rfl
 have e2:Finset.Ico a (b+1)= Finset.Icc a b:=rfl
 obtain ⟨a',rfl⟩:∃ a',a= a'+1:=⟨a-1,by omega⟩
 have e3:Finset.Ico 1 (a'+1)= Finset.Icc 1 a':=rfl
 rw [e1,e2,e3] at qh3
 have hH:∀ n:ℕ,∑ N∈ Finset.Icc 1 n,(1:ℝ)/(N:ℝ)=(harmonic n:ℝ):=by
  intro n; rw [harmonic_eq_sum_Icc,Rat.cast_sum]; simp [one_div]
 rw [hH,hH] at qh3
 have h1:=harmonic_le_one_add_log b
 have h2:=log_add_one_le_harmonic a'
 push_cast at h2 ⊢
 linarith
lemma Zb5 {z:ℝ} (hz:1≤ z) :
   ∑ N∈ Zjk z,(1:ℝ)/ N≤1+(Zr9-1)* Real.log z:=by
 have hlz:0≤ Real.log z:=Real.log_nonneg hz
 have hα:=Zh9
 have q8:∑ N∈ Zjk z,(1:ℝ)/ N≤∑ N∈ Finset.Icc ⌈z⌉₊ ⌊z^ Zr9⌋₊,(1:ℝ)/ N :=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>by positivity
 refine q8.trans ?_
 rcases le_or_gt ⌈z⌉₊ ⌊z^ Zr9⌋₊ with hab | hab
 · have ha:1≤⌈z⌉₊:=Nat.one_le_iff_ne_zero.mpr (by
      intro h; have:=Nat.le_ceil z; rw [h] at this; push_cast at this; linarith)
   refine (Zfq ha hab).trans ?_
   have hb1:(1:ℝ)≤⌊z^ Zr9⌋₊:=by exact_mod_cast ha.trans hab
   have h1:Real.log ⌊z^ Zr9⌋₊≤ Zr9* Real.log z:=by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by linarith) (Nat.floor_le (by positivity))
   have h2:Real.log z≤ Real.log ⌈z⌉₊:=Real.log_le_log (by linarith) (Nat.le_ceil z)
   nlinarith
 · rw [Finset.Icc_eq_empty (by omega),Finset.sum_empty]
   nlinarith
lemma Zaj (R:Finset ℕ) (P:ℕ→ Prop) [DecidablePred P] :
  ∑ N∈ R.filter P,(1:ℝ)/ N= Zqc R P*∑ N∈ R,(1:ℝ)/ N:=by
 classical
 rw [← Zq2,Finset.sum_filter]
 refine Finset.sum_congr rfl fun N _=>?_
 by_cases h:P N <;> simp [h]
lemma Zpo:Zr9=1+((1000:ℕ):ℝ)⁻¹:=by norm_num [Zr9]
lemma Zaz {z:ℝ} (hz:2^1000≤ z) :
  0 < ∑ N∈ Zjk z,(1:ℝ)/ N:=by
 have hz0:0 < z:=lt_of_lt_of_le (by positivity) hz
 have h2:2≤ z^(((1000:ℕ):ℝ)⁻¹):=by
  have:=Real.rpow_le_rpow (by positivity) hz (by positivity:(0:ℝ)≤((1000:ℕ):ℝ)⁻¹)
  rwa [show ((2:ℝ)^1000)=(2:ℝ)^(1000:ℕ) from rfl,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
 have hza:z+2≤ z^ Zr9:=by
  rw [Zpo,Real.rpow_add hz0,Real.rpow_one]
  have:(2:ℝ)≤ z:=le_trans (le_self_pow₀ (by norm_num:(1:ℝ)≤2) (by norm_num)) hz
  have h3:=mul_le_mul_of_nonneg_left h2 hz0.le
  have h4:z+2≤ z*2:=by linarith only [this]
  exact le_trans h4 h3
 set m:=⌈z⌉₊
 have hm1:(m:ℝ) < z+1:=Nat.ceil_lt_add_one hz0.le
 obtain ⟨M,hMm,qom,qc7⟩:∃ M,m≤ M∧ M≤ m+1∧ Odd M:=by
  rcases Nat.even_or_odd m with h | h
  · exact ⟨m+1,by omega,le_rfl,h.add_one⟩
  · exact ⟨m,le_rfl,by omega,h⟩
 have qlx:M∈ Zjk z:=by
  simp only [Zjk,Finset.mem_filter,Finset.mem_Icc]
  refine ⟨⟨hMm,Nat.le_floor ?_⟩,qc7⟩
  have:(M:ℝ)≤ m+1:=by exact_mod_cast qom
  linarith
 have qex:(0:ℝ) < 1/ M:=by
  have:(0:ℝ) < M:=by exact_mod_cast qc7.pos
  positivity
 exact lt_of_lt_of_le qex
  (Finset.single_le_sum (f:=fun N:ℕ=>(1:ℝ)/ N) (fun _ _=>by positivity) qlx)
lemma Zc1 (T:Finset ℕ) {l L:ℝ} (hl:0 < l) (hL:0≤ L)
    (hT:∀ k∈ T,Zr9^ k* l≤ L) :
    (Zr9-1)*∑ k∈ T,Zr9^ k* l≤ Zr9* L:=by
  have hα:=Zh9
  rcases T.eq_empty_or_nonempty with h | h
  · subst h; simp; positivity
  · set m := T.max' h
    have q8:T⊆ Finset.range (m+1):=fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (T.le_max' k hk))
    have h1 : ∑ k ∈ T, Zr9 ^ k * l ≤ ∑ k ∈ Finset.range (m + 1), Zr9 ^ k * l :=
      Finset.sum_le_sum_of_subset_of_nonneg q8 fun k _ _=>by
        have:=pow_nonneg Zmv.le k; positivity
    have h2 : (Zr9 - 1) * ∑ k ∈ Finset.range (m + 1), Zr9 ^ k * l =
        (Zr9^(m+1)-1)* l:=by
      rw [← Finset.sum_mul,geom_sum_eq hα.ne']
      field_simp [show Zr9-1≠0 by linarith]
    have h3:Zr9^ m* l≤ L:=hT m (T.max'_mem h)
    have h4:0≤ Zr9^ m:=pow_nonneg Zmv.le m
    calc (Zr9-1)*∑ k∈ T,Zr9^ k* l
        ≤ (Zr9-1)*∑ k∈ Finset.range (m+1),Zr9^ k* l :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _=(Zr9^(m+1)-1)* l:=h2
      _≤ Zr9*(Zr9^ m* l):=by rw [pow_succ]; nlinarith
      _≤ Zr9* L:=mul_le_mul_of_nonneg_left h3 Zmv.le
theorem Zdp (h:Zqj):Zr6:=by
  obtain ⟨c,C₀,x₀,hc,hyp0⟩:=h
  set C := |C₀| with hCdef
  have hC:0≤ C:=abs_nonneg _
  have hα:=Zh9
  have hα0:=Zmv
  have hyp : ∀ x : ℝ, x₀ ≤ x → 1 ≤ x →
      Zqc (Zjk (x^ Zr9)) (fun N=>¬ Zri x N)≤ C* x^(-c) ∧
      Zqc (Zjk (x^(Zr9^2))) (fun N=>¬ Zri x N)≤ C* x^(-c) ∧
      ∀ E : Set ℕ, |Zqc (Zjk (x ^ Zr9)) (fun N => Zs8 x N ∈ E) -
        Zqc (Zjk (x ^ (Zr9 ^ 2))) (fun N => Zs8 x N ∈ E)| ≤
          C* Real.log x^(-c):=by
    intro x hx hx1
    obtain ⟨h1,h2,h3⟩:=hyp0 x hx
    have hx':∀ t:ℝ,0≤ t→ C₀* t≤ C* t:=fun t ht =>
      mul_le_mul_of_nonneg_right (le_abs_self C₀) ht
    refine ⟨h1.trans (hx' _ (Real.rpow_nonneg (by linarith) _)),
      h2.trans (hx' _ (Real.rpow_nonneg (by linarith) _)),fun E=>?_⟩
    exact (h3 E).trans (hx' _ (Real.rpow_nonneg (Real.log_nonneg hx1) _))
  set x₁:=max x₀ 2 with hx₁
  set X₁:=max (x₁^ Zr9) (max (2^1000) (Real.exp 1)) with hX₁
  set r:=Zr9^(-c) with hr
  have hr1:r < 1:=Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  set K₁:=C+2* C/(1- r) with qk6
  have hK₁:0≤ K₁:=by
    have:0 < 1- r:=by linarith
    have:0≤2* C/(1- r):=div_nonneg (by linarith) this.le
    linarith
  set K₂:=K₁* Zr9^ c with qk5
  have hK₂:0≤ K₂:=mul_nonneg hK₁ (Real.rpow_nonneg hα0.le _)
  set K₃:=K₂*(1/(Zr9-1)+ Zr9+1) with qks
  set K:=max K₃ (Real.log X₁^ c) with qc8
  refine ⟨K,c,hc,fun N₀ hN₀ x hx=>?_⟩
  have qje:Real.exp 1≤ X₁:=le_trans (le_max_right _ _) (le_max_right _ _)
  have hlX₁:1≤ Real.log X₁:=by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) qje
  have qgn:0 < Real.log N₀:=Real.log_pos (by linarith)
  have hδ:0≤ Real.log N₀^(-c):=Real.rpow_nonneg qgn.le _
  have hlx:0≤ Real.log x:=Real.log_nonneg hx
  rcases lt_or_ge N₀ X₁ with q3 | q7
  ·
    have h1 : ∑ M ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun M => Odd M ∧ N₀ < (Zq0 M : ℝ)),
        (1:ℝ)/ M≤1+ Real.log x :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _=>by positivity).trans (sum_Icc_inv_bounds hx).2
    have h2 : 1 ≤ K * Real.log N₀ ^ (-c) := by
      have ha:Real.log X₁^(-c)≤ Real.log N₀^(-c) :=
        Real.rpow_le_rpow_of_nonpos qgn (Real.log_le_log (by linarith) q3.le) (by linarith)
      have hb:Real.log X₁^ c* Real.log X₁^(-c)=1:=by
        rw [Real.rpow_neg (by linarith),mul_inv_cancel₀ (Real.rpow_pos_of_pos (by linarith) _).ne']
      have hc':Real.log X₁^ c≤ K:=le_max_right _ _
      have qd:0≤ Real.log X₁^(-c):=Real.rpow_nonneg (by linarith) _
      calc (1 : ℝ) = Real.log X₁ ^ c * Real.log X₁ ^ (-c) := hb.symm
        _ ≤ K * Real.log N₀ ^ (-c) :=
          mul_le_mul hc' ha qd (le_trans (Real.rpow_nonneg (by linarith) _) hc')
    nlinarith
  ·
    have hx₁2:2≤ x₁:=le_max_right _ _
    have qlv:x₁^ Zr9≤ N₀:=le_trans (le_max_left _ _) q7
    have qoh:Real.exp 1≤ N₀:=le_trans qje q7
    have hl1:1≤ Real.log N₀:=by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) qoh
    have qea:0 < N₀:=by linarith
    set t:=N₀^(1/ Zr9) with ht
    have htα:t^ Zr9= N₀:=by
      rw [ht,← Real.rpow_mul qea.le,one_div_mul_cancel hα0.ne',Real.rpow_one]
    have qjw:x₁≤ t:=by
      have:=Real.rpow_le_rpow (by positivity) qlv (by positivity:(0:ℝ)≤1/ Zr9)
      rwa [← Real.rpow_mul (by positivity),mul_one_div_cancel hα0.ne',Real.rpow_one] at this
    have ht1:1 < t:=by linarith
    have qpl:t≤ N₀:=by rw [← htα]; exact Zb6 ht1.le
    have q9:Real.log t= Real.log N₀/ Zr9:=by rw [ht,Real.log_rpow qea]; ring
    have qgw : Real.log t ^ (-c) = Zr9 ^ c * Real.log N₀ ^ (-c) := by
      rw [q9, div_eq_mul_inv, Real.mul_rpow qgn.le (inv_nonneg.mpr hα0.le),
        Real.inv_rpow hα0.le,Real.rpow_neg hα0.le,inv_inv,mul_comm]
    have hyp1 : ∀ y : ℝ, x₁ ≤ y →
        Zqc (Zjk (y^(Zr9^2))) (fun N=>¬ Zri y N)≤ C* y^(-c) ∧
        ∀ E : Set ℕ, |Zqc (Zjk (y ^ Zr9)) (fun N => Zs8 y N ∈ E) -
          Zqc (Zjk (y ^ (Zr9 ^ 2))) (fun N => Zs8 y N ∈ E)| ≤
            C* Real.log y^(-c):=fun y hy =>
      ⟨(hyp y (le_trans (le_max_left _ _) hy) (by linarith)).2.1,
        (hyp y (le_trans (le_max_left _ _) hy) (by linarith)).2.2⟩
    have qlh : ∀ k : ℕ, Zqc (Zjk (t ^ (Zr9 ^ (k + 1))))
        (fun M=>N₀ < (Zq0 M:ℝ))≤ K₂* Real.log N₀^(-c):=by
      intro k
      have qs : ∑ N ∈ Zjk (t ^ Zr9), (1 : ℝ) / N ≠ 0 := by
        have qi5:2^1000≤ N₀ :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) q7
        rw [htα]; exact (Zaz qi5).ne'
      have qii:=Zha (w:=N₀) qpl qs
      have hA:=(hyp t (le_trans (le_max_left _ _) qjw) ht1.le).1
      have hit:=Zg1 qjw ht1.le N₀ hyp1 k
      have qk4:=Zk5 hc hC ht1 k
      have htc:=Zl ht1 hc.le
      have qal:Zqc (Zjk (t^(Zr9^(k+1)))) (fun M=>N₀ < (Zq0 M:ℝ)) ≤
          Zqc (Zjk ((t ^ (Zr9 ^ k)) ^ Zr9)) (fun N => ¬ (Zri (t ^ (Zr9 ^ k)) N ∧
            (Zq0 (Zs8 (t^(Zr9^ k)) N):ℝ)≤ N₀)):=by
        rw [← Zbb (by linarith)]
        refine Zio _ fun M _ hM hP=>?_
        have h1:=Zai hP.1
        have h2:(Zq0 M:ℝ)≤ Zq0 (Zs8 (t^(Zr9^ k)) M):=by exact_mod_cast h1
        linarith [hP.2]
      have hcompl:=Zby (Zjk ((t^(Zr9^ k))^ Zr9))
        (fun N=>Zri (t^(Zr9^ k)) N∧(Zq0 (Zs8 (t^(Zr9^ k)) N):ℝ)≤ N₀)
      have hg : Zo3 N₀ (t ^ (Zr9 ^ k)) = Zqc (Zjk ((t ^ (Zr9 ^ k)) ^ Zr9))
          (fun N=>Zri (t^(Zr9^ k)) N ∧
            (Zq0 (Zs8 (t^(Zr9^ k)) N):ℝ)≤ N₀):=rfl
      have hK : C * t ^ (-c) + 2 * C / (1 - r) * Real.log t ^ (-c) ≤
          K₂* Real.log N₀^(-c):=by
        have:C* t^(-c)≤ C* Real.log t^(-c):=mul_le_mul_of_nonneg_left htc hC
        calc _≤ C* Real.log t^(-c)+2* C/(1- r)* Real.log t^(-c):=by linarith
          _= K₁* Real.log t^(-c):=by rw [qk6]; ring
          _= K₂* Real.log N₀^(-c):=by rw [qgw,qk5]; ring
      rw [hg] at hit
      linarith
    set l:=Real.log N₀ with hl
    have hzk:∀ k:ℕ,t^(Zr9^(k+1))= Real.exp (Zr9^ k* l):=by
      intro k
      rw [Real.rpow_def_of_pos (by linarith),q9,pow_succ]
      congr 1
      field_simp
    have qoq:∀ k:ℕ,(Real.exp (Zr9^ k* l))^ Zr9= Real.exp (Zr9^(k+1)* l):=by
      intro k; rw [← Real.exp_mul,pow_succ]; ring_nf
    have qkh:∀ k:ℕ,∑ M∈(Zjk (t^(Zr9^(k+1)))).filter
        (fun M=>N₀ < (Zq0 M:ℝ)),(1:ℝ)/ M ≤
          K₂* Real.log N₀^(-c)*(1+(Zr9-1)*(Zr9^ k* l)):=by
      intro k
      rw [Zaj]
      have hz1:1≤ t^(Zr9^(k+1)):=by
        rw [hzk]; exact Real.one_le_exp (by have:=pow_nonneg hα0.le k; positivity)
      have qm:Real.log (t^(Zr9^(k+1)))= Zr9^ k* l:=by rw [hzk,Real.log_exp]
      have:=Zb5 hz1
      rw [qm] at this
      exact mul_le_mul (qlh k) this (Zjy _) (mul_nonneg hK₂ hδ)
    set Kmax:=⌊Real.log x/(Zr9-1)⌋₊ with hKmax
    set T:=(Finset.range (Kmax+1)).filter (fun k=>Zr9^ k* l≤ Real.log x) with hT
    have qdx:(Finset.Icc 1 ⌊x⌋₊).filter (fun M=>Odd M∧ N₀ < (Zq0 M:ℝ)) ⊆
        T.biUnion (fun k=>(Zjk (t^(Zr9^(k+1)))).filter
          (fun M=>N₀ < (Zq0 M:ℝ))):=by
      intro M hM
      simp only [Finset.mem_filter,Finset.mem_Icc] at hM
      obtain ⟨⟨hM1,hMx⟩,qc7,qiq⟩:=hM
      have hMN:N₀ < M:=lt_of_lt_of_le qiq (by exact_mod_cast Ze0 M)
      have qex:(0:ℝ) < M:=by linarith
      have hMx':(M:ℝ)≤ x:=le_trans (Nat.cast_le.mpr hMx) (Nat.floor_le (by linarith))
      have qo : ∃ k : ℕ, (M : ℝ) < Real.exp (Zr9 ^ (k + 1) * l) := by
        obtain ⟨k,hk⟩:=((tendsto_pow_atTop_atTop_of_one_lt hα).eventually_gt_atTop
          (Real.log M/ l)).exists
        refine ⟨k,?_⟩
        rw [← Real.log_lt_iff_lt_exp qex]
        have:Zr9^ k≤ Zr9^(k+1):=pow_le_pow_right₀ hα.le (Nat.le_succ k)
        rw [div_lt_iff₀ (by linarith)] at hk
        nlinarith
      set k:=Nat.find qo with hkdef
      have hk1:(M:ℝ) < Real.exp (Zr9^(k+1)* l):=Nat.find_spec qo
      have hk0 : Real.exp (Zr9 ^ k * l) ≤ M := by
        rcases Nat.eq_zero_or_pos k with h0 | qd
        · rw [h0,pow_zero,one_mul,hl,Real.exp_log qea]; exact hMN.le
        · obtain ⟨j,hj⟩:∃ j,k= j+1:=⟨k-1,by omega⟩
          have:=Nat.find_min qo (show j < k by omega)
          rw [hj]; exact not_lt.mp this
      have hkT:Zr9^ k* l≤ Real.log x:=by
        rw [Real.le_log_iff_exp_le (by linarith)]; linarith
      refine Finset.mem_biUnion.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hkT⟩,
        Finset.mem_filter.mpr ⟨?_,qiq⟩⟩
      · have hb:=one_add_mul_le_pow (show (-2:ℝ)≤ Zr9-1 by linarith) k
        rw [add_sub_cancel] at hb
        have h1:Zr9^ k≤ Real.log x:=by nlinarith [pow_nonneg hα0.le k]
        have h2:(k:ℝ)≤ Real.log x/(Zr9-1):=by
          rw [le_div_iff₀ (by linarith)]; linarith
        exact Nat.lt_succ_of_le (Nat.le_floor h2)
      · simp only [Zjk,Finset.mem_filter,Finset.mem_Icc]
        refine ⟨⟨Nat.ceil_le.mpr ?_,Nat.le_floor ?_⟩,qc7⟩
        · rw [hzk]; exact hk0
        · rw [hzk,qoq]; exact hk1.le
    have qhl:∑ M∈(Finset.Icc 1 ⌊x⌋₊).filter (fun M=>Odd M∧ N₀ < (Zq0 M:ℝ)),
        (1:ℝ)/ M≤∑ k∈ T,K₂* Real.log N₀^(-c)*(1+(Zr9-1)*(Zr9^ k* l)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg qdx fun _ _ _=>by positivity).trans
        ((Zj _ _ _ fun _=>by positivity).trans
          (Finset.sum_le_sum fun k _=>qkh k))
    have hTc : (T.card : ℝ) ≤ Real.log x / (Zr9 - 1) + 1 := by
      have h1:T.card≤ Kmax+1:=(Finset.card_filter_le _ _).trans (by simp)
      have h2:(Kmax:ℝ)≤ Real.log x/(Zr9-1) :=
        Nat.floor_le (div_nonneg hlx (by linarith))
      have h3:(T.card:ℝ)≤ Kmax+1:=by exact_mod_cast h1
      linarith
    have qbc:=Zc1 T (by linarith:0 < l) hlx
      (fun k hk=>(Finset.mem_filter.mp hk).2)
    have qe4 : ∑ k ∈ T, K₂ * Real.log N₀ ^ (-c) * (1 + (Zr9 - 1) * (Zr9 ^ k * l)) =
        K₂* Real.log N₀^(-c)*(T.card+(Zr9-1)*∑ k∈ T,Zr9^ k* l):=by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]; simp
    rw [qe4] at qhl
    have Zst:0≤1/(Zr9-1):=by
      have:0 < Zr9-1:=by linarith
      positivity
    have qa4 : (T.card : ℝ) + (Zr9 - 1) * ∑ k ∈ T, Zr9 ^ k * l ≤
        (1/(Zr9-1)+ Zr9+1)*(1+ Real.log x):=by
      have e:Real.log x/(Zr9-1)=1/(Zr9-1)* Real.log x:=by ring
      rw [e] at hTc
      have e2 : (1 / (Zr9 - 1) + Zr9 + 1) * (1 + Real.log x) =
          1 / (Zr9 - 1) + 1 / (Zr9 - 1) * Real.log x + Zr9 + Zr9 * Real.log x +
            1+ Real.log x:=by ring
      rw [e2]
      linarith [mul_nonneg Zst hlx,mul_nonneg hα0.le hlx]
    have hKK:K₃≤ K:=le_max_left _ _
    calc _ ≤ K₂ * Real.log N₀ ^ (-c) * (T.card + (Zr9 - 1) * ∑ k ∈ T, Zr9 ^ k * l) := qhl
      _ ≤ K₂* Real.log N₀^(-c)*((1/(Zr9-1)+ Zr9+1)*(1+ Real.log x)) :=
          mul_le_mul_of_nonneg_left qa4 (mul_nonneg hK₂ hδ)
      _= K₃* Real.log N₀^(-c)*(1+ Real.log x):=by rw [qks]; ring
      _ ≤ K * Real.log N₀ ^ (-c) * (1 + Real.log x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK hδ) (by linarith)
end TaoCollatz
end Tao_Reduction3

section Tao_Offset
namespace TaoCollatz
def Zqb:ℕ→ ℕ→ List ℕ
 | 0,_=>[]
 | n+1,N=>nu N :: Zqb n (syr N)
def Znz:List ℕ→ ℕ
 | []=>0
 | a :: l=>3^ l.length+2^ a* Znz l
lemma Zff (n N:ℕ):(Zqb n N).length= n:=by
 induction n generalizing N with
 | zero=>rfl
 | succ n ih=>simp [Zqb,ih]
lemma Zkn {n N:ℕ} (hN:Odd N):∀ a∈ Zqb n N,1≤ a:=by
 induction n generalizing N with
 | zero=>simp [Zqb]
 | succ n ih =>
   intro a ha
   simp only [Zqb,List.mem_cons] at ha
   rcases ha with rfl | ha
   · exact Zhh hN
   · exact ih (Zps N) a ha
theorem Zfh (n N:ℕ) :
   2^(Zqb n N).sum* syr^[n] N=3^ n* N+ Znz (Zqb n N):=by
 induction n generalizing N with
 | zero=>simp [Zqb,Znz]
 | succ n ih =>
   simp only [Zqb,List.sum_cons,Znz,Zff,Function.iterate_succ_apply]
   rw [pow_add,mul_assoc,ih (syr N),mul_add,← mul_assoc,mul_comm (2^ nu N) (3^ n),
    mul_assoc,← Za1,pow_succ]
   ring
lemma Zhm (l:List ℕ):Znz l≤3^ l.length*2^ l.sum:=by
 induction l with
 | nil=>simp [Znz]
 | cons a l ih =>
   simp only [Znz,List.length_cons,List.sum_cons,pow_succ,pow_add]
   have h1:1≤2^ a*2^ l.sum:=Nat.one_le_iff_ne_zero.mpr (by positivity)
   have h2:2^ a* Znz l≤2^ a*(3^ l.length*2^ l.sum) :=
      Nat.mul_le_mul_left _ ih
   have h3:3^ l.length*1≤3^ l.length*(2^ a*2^ l.sum):=Nat.mul_le_mul_left _ h1
   have h4:2^ a*(3^ l.length*2^ l.sum)=3^ l.length*(2^ a*2^ l.sum):=by ring
   rw [h4] at h2
   generalize 2^ a* Znz l= X at *
   generalize 3^ l.length= A at *
   generalize 2^ a*2^ l.sum= P at *
   nlinarith
lemma Zg4 {l:List ℕ} (hl:l≠[]) (qd:∀ a∈ l,1≤ a):Odd (Znz l):=by
  induction l with
  | nil=>exact absurd rfl hl
  | cons a l ih =>
    simp only [Znz]
    rcases eq_or_ne l [] with rfl | qs
    · simp [Znz]
    · have ha:1≤ a:=qd a (by simp)
      have qfc:Even (2^ a* Znz l):=by
       obtain ⟨b,rfl⟩:∃ b,a= b+1:=⟨a-1,by omega⟩
       exact (Nat.even_pow.mpr ⟨even_two,by omega⟩).mul_right _
      exact (Odd.pow (by decide:Odd 3)).add_even qfc
lemma Zcm {l:List ℕ} (hl:l≠[]) (qd:∀ a∈ l,1≤ a):1≤ l.sum:=by
 obtain ⟨a,l',rfl⟩:=List.exists_cons_of_ne_nil hl
 have:=qd a (by simp)
 simp; omega
lemma Za8 {a b u v:ℕ} (hu:Odd u) (hv:Odd v)
   (h:2^ a* u=2^ b* v):a= b∧ u= v:=by
 wlog hab:a≤ b generalizing a b u v
 · obtain ⟨h1,h2⟩:=this hv hu h.symm (by omega)
   exact ⟨h1.symm,h2.symm⟩
 obtain ⟨d,rfl⟩:∃ d,b= a+ d:=⟨b- a,by omega⟩
 rw [pow_add,mul_assoc] at h
 have h':u=2^ d* v:=Nat.eq_of_mul_eq_mul_left (by positivity) h
 rcases Nat.eq_zero_or_pos d with rfl | hd
 · simpa using h'
 · exfalso
   obtain ⟨d',rfl⟩:∃ d',d= d'+1:=⟨d-1,by omega⟩
   rw [h',pow_succ] at hu
   exact (Nat.not_even_iff_odd.mpr hu) ⟨2^ d'* v,by ring⟩
theorem Ze9 (n:ℕ):∀ (N M:ℕ) (l:List ℕ),l.length= n→(∀ a∈ l,1≤ a) →
    Odd M→2^ l.sum* M=3^ n* N+ Znz l→ l= Zqb n N∧ M= syr^[n] N:=by
  induction n with
  | zero =>
    intro N M l hl _ _ h
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp [Znz] at h
    simp [Zqb,h]
  | succ n ih =>
    intro N M l hl qd hM h
    obtain ⟨a,r,rfl⟩:=List.exists_cons_of_length_eq_add_one hl
    have hr:r.length= n:=by simpa using hl
    have qbs:∀ b∈ r,1≤ b:=fun b hb=>qd b (by simp [hb])
    simp only [List.sum_cons,Znz,hr] at h
    have qb3:3^ n*(2^ nu N* syr N)+2^ a* Znz r=2^ a*(2^ r.sum* M):=by
      rw [← Za1]; rw [pow_add,mul_assoc] at h; rw [h]; ring
    rcases eq_or_ne r [] with rfl | qs
    ·
      simp only [List.length_nil] at hr
      subst hr
      simp only [Znz,mul_zero,add_zero,List.sum_nil,pow_zero,one_mul] at qb3
      obtain ⟨h1,h2⟩:=Za8 (Zps N) hM qb3
      simp [Zqb,h1,h2]
    · have qa3:=Zg4 qs qbs
      have hs:=Zcm qs qbs
      have hge:Znz r≤2^ r.sum* M:=by
        have:2^ a* Znz r≤2^ a*(2^ r.sum* M):=by rw [← qb3]; omega
        exact Nat.le_of_mul_le_mul_left this (by positivity)
      set u:=2^ r.sum* M- Znz r with hu
      have qgz:2^ r.sum* M= u+ Znz r:=by omega
      have qlb:Odd u:=by
        have he:Even (2^ r.sum* M):=by
          obtain ⟨s,hs'⟩:∃ s,r.sum= s+1:=⟨r.sum-1,by omega⟩
          rw [hs']; exact (Nat.even_pow.mpr ⟨even_two,by omega⟩).mul_right _
        rw [qgz] at he
        rcases Nat.even_or_odd u with hu' | hu'
        · exact absurd (by simpa using (Nat.even_add.mp he).mp hu') (Nat.not_even_iff_odd.mpr qa3)
        · exact hu'
      have h3:2^ nu N*(3^ n* syr N)=2^ a* u:=by
        rw [qgz,mul_add] at qb3; linarith
      obtain ⟨h4,h5⟩:=Za8 ((Odd.pow (by decide:Odd 3)).mul (Zps N))
        qlb h3
      have h6:2^ r.sum* M=3^ n* syr N+ Znz r:=by rw [qgz,← h5]
      obtain ⟨h7,h8⟩:=ih (syr N) M r hr qbs hM h6
      refine ⟨?_,?_⟩
      · simp [Zqb,h4,h7]
      · rw [Function.iterate_succ_apply,h8]
lemma Zgw:∀ (l l':List ℕ),l.length= l'.length→(∀ a∈ l,1≤ a) →
    (∀ a∈ l',1≤ a)→ Znz l= Znz l'→ l.sum= l'.sum→ l= l':=by
  intro l
  induction l with
  | nil=>intro l' h _ _ _ _; exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons a r ih =>
    intro l' q2 qd ql3 qbe qg
    obtain ⟨a',r',rfl⟩:=List.exists_cons_of_length_eq_add_one q2.symm
    have hlr:r.length= r'.length:=by simpa using q2
    have qbs:∀ b∈ r,1≤ b:=fun b hb=>qd b (by simp [hb])
    have qf0:∀ b∈ r',1≤ b:=fun b hb=>ql3 b (by simp [hb])
    simp only [Znz,hlr] at qbe
    have qle:2^ a* Znz r=2^ a'* Znz r':=by omega
    rcases eq_or_ne r [] with rfl | qs
    · have:r'=[]:=List.length_eq_zero_iff.mp (by simpa using hlr.symm)
      subst this
      simp at qg; simp [qg]
    · have qoc:r'≠[]:=by
       intro h; subst h; exact qs (List.length_eq_zero_iff.mp hlr)
      obtain ⟨h1,h2⟩:=Za8 (Zg4 qs qbs)
       (Zg4 qoc qf0) qle
      subst h1
      have hs:r.sum= r'.sum:=by simp at qg; omega
      rw [ih r' hlr qbs qf0 h2 hs]
end TaoCollatz
end Tao_Offset

section Tao_Syrac
open Finset
namespace TaoCollatz
def Zqr {n:ℕ} (f:Fin n→ ℕ):List ℕ:=List.ofFn fun i=>f i+1
noncomputable def Zlq {n:ℕ} (f:Fin n→ ℕ):ℝ:=(1/2:ℝ)^(Zqr f).sum
noncomputable def Zne (n:ℕ) (l:List ℕ):ZMod (3^ n) :=
 (Znz l:ZMod (3^ n))*((2:ZMod (3^ n))^ l.sum)⁻¹
open Classical in
noncomputable def Znm (n:ℕ) (Y:ZMod (3^ n)):ℝ :=
 ∑' f:Fin n→ ℕ,if Zne n (Zqr f)= Y then Zlq f else 0
noncomputable def Zmn (n:ℕ) (ξ:ZMod (3^ n)):ℂ :=
 ∑' f:Fin n→ ℕ,(Zlq f:ℂ) *
  Complex.exp (-2* Real.pi* Complex.I *
     ((ξ.val*(Zne n (Zqr f)).val:ℕ):ℂ)/(3^ n:ℂ))
def Zp0:Prop :=
  ∀ A:ℝ,0 < A→∃ C:ℝ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ‖Zmn n ξ‖≤ C*(n:ℝ)^(-A)
def Zp8 : Prop :=
  ∀ A : ℝ,0 < A→∃ C:ℝ,∀ m n:ℕ,1≤ m→ m≤ n →
    ∑ Y : ZMod (3 ^ n), |Znm n Y - (3 : ℝ) ^ ((m : ℤ) - n) *
      ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter (fun Y'=>Y'.val%3^ m= Y.val%3^ m),
        Znm n Y'| ≤ C*(m:ℝ)^(-A)
def Zq1 : Prop :=
  ∀ c₀ : ℝ, 0 < c₀ → ∃ C c₁ : ℝ, 0 < c₁ ∧ ∀ (n n' : ℕ), (2 + c₀) * n ≤ n' →
    ∀ (R : Finset ℕ) (w : ℕ → ℝ), (∀ N ∈ R, Odd N) → (∀ N ∈ R, 0 ≤ w N) → ∑ N ∈ R, w N = 1 →
      (∑ b ∈ (range (2 ^ n')).filter Odd,
          |(∑ N∈ R.filter (fun N=>N%2^ n'= b),w N)-(2:ℝ)^(1-(n':ℤ))|
        ≤ (2:ℝ)^(-(n':ℤ))) →
      ∀ Fs : Finset (Fin n → ℕ),
        ∑ f ∈ Fs, |(∑ N ∈ R.filter (fun N => Zqb n N = Zqr f), w N) - Zlq f|
          ≤ C*(2:ℝ)^(-(c₁* n))
end TaoCollatz
end Tao_Syrac

section Tao_Valuation
open Finset
namespace TaoCollatz
def Zr5 (n:ℕ) (l:List ℕ) (N:ℕ):Prop :=
 (3^ n* N+ Znz l)%2^(l.sum+1)=2^ l.sum
instance (n:ℕ) (l:List ℕ):DecidablePred (Zr5 n l):=fun _=>by
 unfold Zr5; infer_instance
lemma Zbf {s M:ℕ} (hM:Odd M):(2^ s* M)%2^(s+1)=2^ s:=by
 obtain ⟨k,rfl⟩:=hM
 rw [show 2^ s*(2* k+1)=2^ s+2^(s+1)* k by ring,Nat.add_mul_mod_self_left,
  Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
lemma Zf2 {n N:ℕ} (hn:1≤ n) {l:List ℕ} (hl:l.length= n)
   (qd:∀ a∈ l,1≤ a):Zqb n N= l↔ Zr5 n l N:=by
 constructor
 · rintro rfl
   unfold Zr5
   rw [← Zfh]
   apply Zbf
   obtain ⟨m,rfl⟩:∃ m,n= m+1:=⟨n-1,by omega⟩
   rw [Function.iterate_succ_apply']; exact Zps _
 · intro h
   unfold Zr5 at h
   set X:=3^ n* N+ Znz l
   have hX:X=2^ l.sum*(2*(X/2^(l.sum+1))+1):=by
      have:=Nat.div_add_mod X (2^(l.sum+1))
      rw [h,pow_succ] at this
      rw [pow_succ] at *
      nth_rewrite 1 [← this]; ring
   exact (Ze9 n N _ l hl qd ⟨_,rfl⟩ hX.symm).1.symm
lemma Zmt {n k:ℕ} {l:List ℕ} (hk:l.sum+1≤ k) (N:ℕ) :
  Zr5 n l (N%2^ k)↔ Zr5 n l N:=by
 unfold Zr5
 have h1:N%2^ k ≡ N [MOD 2^(l.sum+1)] :=
  (Nat.mod_modEq N (2^ k)).of_dvd (pow_dvd_pow 2 hk)
 have h2:3^ n*(N%2^ k)+ Znz l ≡ 3^ n* N+ Znz l [MOD 2^(l.sum+1)] :=
  (h1.mul_left _).add_right _
 rw [h2]
lemma Znw {n N:ℕ} (hn:1≤ n) {l:List ℕ} (hl:l.length= n)
   (qd:∀ a∈ l,1≤ a) (h:Zr5 n l N):Odd N:=by
 have qs:l≠[]:=by rintro rfl; simp at hl; omega
 have hs:=Zcm qs qd
 have qa3:=Zg4 qs qd
 unfold Zr5 at h
 have qfc:Even (3^ n* N+ Znz l):=by
   have:=Nat.div_add_mod (3^ n* N+ Znz l) (2^(l.sum+1))
   rw [h] at this
   rw [← this]
   obtain ⟨s,hs'⟩:∃ s,l.sum= s+1:=⟨l.sum-1,by omega⟩
   rw [hs']
   exact ((Nat.even_pow.mpr ⟨even_two,by omega⟩).mul_right _).add
      (Nat.even_pow.mpr ⟨even_two,by omega⟩)
 rcases Nat.even_or_odd N with hN | hN
 · exfalso
   have:Even (3^ n* N):=hN.mul_left _
   exact (Nat.not_even_iff_odd.mpr qa3) ((Nat.even_add.mp qfc).mp this)
 · exact hN
lemma Zj4 {k K r:ℕ} (hkK:k≤ K) (hr:r < 2^ k) :
    ((range (2^ K)).filter (fun b=>b%2^ k= r)).card=2^(K- k):=by
   have hK:2^ K=2^(K- k)*2^ k:=by rw [← pow_add,Nat.sub_add_cancel hkK]
   have qd:0 < 2^ k:=by positivity
   have:(range (2^ K)).filter (fun b=>b%2^ k= r) =
      (range (2^(K- k))).image (fun q=>q*2^ k+ r):=by
    ext b
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hb,hbr⟩
      refine ⟨b/2^ k,?_,?_⟩
      · rw [Nat.div_lt_iff_lt_mul qd,← hK]; exact hb
      · have:=Nat.div_add_mod b (2^ k); rw [hbr] at this; linarith
    · rintro ⟨q,hq,rfl⟩
      refine ⟨?_,?_⟩
      · rw [hK]
        have:q+1≤2^(K- k):=hq
        nlinarith
      · rw [Nat.mul_comm,Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
   rw [this,card_image_of_injective _ (fun q q' h=>by
    simpa [Nat.mul_right_cancel_iff qd] using h),card_range]
lemma Zat (n:ℕ) (l:List ℕ) :
    ∃ r < 2^(l.sum+1),∀ N,Zr5 n l N↔ N%2^(l.sum+1)= r:=by
  set k:=l.sum+1
  have qj2:Nat.Coprime (3^ n) (2^ k):=Nat.Coprime.pow _ _ (by norm_num)
  set u:ZMod (2^ k):=((2^ l.sum:ℕ)-(Znz l:ZMod (2^ k))) *
    ((ZMod.unitOfCoprime (3^ n) qj2)⁻¹:(ZMod (2^ k))ˣ)
  have hk0:NeZero (2^ k):=⟨by positivity⟩
  refine ⟨u.val,ZMod.val_lt u,fun N=>?_⟩
  have hs:2^ l.sum < 2^ k:=Nat.pow_lt_pow_right (by norm_num) (by omega)
  have key:Zr5 n l N↔((N:ZMod (2^ k))= u):=by
    unfold Zr5
    rw [← Nat.mod_eq_of_lt hs,← ZMod.natCast_eq_natCast_iff']
    push_cast
    have h3:((3:ZMod (2^ k))^ n)=((ZMod.unitOfCoprime (3^ n) qj2:(ZMod (2^ k))ˣ) :
        ZMod (2^ k)):=by simp [ZMod.unitOfCoprime]
    constructor
    · intro h
      rw [h3] at h
      simp only [u]
      push_cast
      rw [← h,add_sub_cancel_right,mul_comm,← mul_assoc,Units.inv_mul,one_mul]
    · intro h
      rw [h,h3]
      simp only [u]
      push_cast
      rw [mul_comm (_- _) _,← mul_assoc,Units.mul_inv,one_mul,sub_add_cancel]
  rw [key]
  constructor
  · intro h; rw [← h,ZMod.val_natCast]
  · intro h
    rw [← ZMod.natCast_zmod_val u,ZMod.natCast_eq_natCast_iff',h,
      Nat.mod_eq_of_lt (ZMod.val_lt u)]
lemma Zmd (n:ℕ) (l:List ℕ) {K:ℕ} (hK:l.sum+1≤ K) :
  ((range (2^ K)).filter (Zr5 n l)).card=2^(K-(l.sum+1)):=by
 obtain ⟨r,hr,qb5⟩:=Zat n l
 rw [← Zj4 hK hr]
 congr 1
 ext b; simp [qb5]
end TaoCollatz
end Tao_Valuation

section Tao_Prop19
open Finset
namespace TaoCollatz
variable {n:ℕ}
lemma Zch:Function.Injective (@Zqr n):=fun f g h=>by
 funext i
 have:=congrFun (List.ofFn_injective h) i
 simpa using this
lemma Zfg (f:Fin n→ ℕ):(Zqr f).length= n:=by simp [Zqr]
lemma Zke (f:Fin n→ ℕ):∀ a∈ Zqr f,1≤ a:=by
 intro a ha
 simp only [Zqr,List.mem_ofFn] at ha
 obtain ⟨i,rfl⟩:=ha
 omega
lemma Zku (f:Fin n→ ℕ):(Zqr f).sum=∑ i,(f i+1):=List.sum_ofFn
lemma Zd7 (r:ℝ) (f:Fin n→ ℕ):r^(Zqr f).sum=∏ i,r^(f i+1):=by
 rw [Zku,Finset.prod_pow_eq_pow_sum]
def box (n K:ℕ):Finset (Fin n→ ℕ):=Fintype.piFinset fun _=>range K
lemma Zix (K:ℕ) (h:ℕ→ ℝ) :
  ∑ f∈ box n K,∏ i,h (f i)=(∑ a∈ range K,h a)^ n:=by
 rw [box,← Finset.prod_univ_sum (fun _:Fin n=>range K) (fun _ a=>h a)]
 simp
lemma Zbw (r:ℝ) (K:ℕ) (hr:r≠1) :
  ∑ a∈ range K,r^(a+1)= r*(1- r^ K)/(1- r):=by
 have h1:(1- r)≠0:=sub_ne_zero.mpr (Ne.symm hr)
 simp_rw [pow_succ,← Finset.sum_mul,geom_sum_eq hr]
 field_simp
 ring
lemma Zan {r:ℝ} (hr0:0≤ r) (hr1:r < 1) (K:ℕ) :
  ∑ a∈ range K,r^(a+1)≤ r/(1- r):=by
 rw [Zbw r K hr1.ne]
 have:0≤ r^ K:=pow_nonneg hr0 K
 apply div_le_div_of_nonneg_right _ (by linarith)
 nlinarith
lemma Zgm {Fs:Finset (Fin n→ ℕ)} {f:Fin n→ ℕ} (hf:f∈ Fs) :
  f∈ box n (Fs.sup (fun g=>univ.sup g)+1):=by
 simp only [box,Fintype.mem_piFinset,mem_range]
 intro i
 have h1:f i≤ univ.sup f:=Finset.le_sup (f:=f) (mem_univ i)
 have h2:univ.sup f≤ Fs.sup (fun g=>univ.sup g):=Finset.le_sup (f:=fun g=>univ.sup g) hf
 omega
lemma Zhv {θ : ℝ} (hθ1 : 1 ≤ θ) (hθ2 : θ < 2) (n' : ℕ) (Fs : Finset (Fin n → ℕ)) :
    ∑ f ∈ Fs.filter (fun f => n' ≤ (Zqr f).sum), Zlq f ≤
      (θ^ n')⁻¹*(θ/(2- θ))^ n:=by
  have hθ0:0 < θ:=by linarith
  set K:=Fs.sup (fun g=>univ.sup g)+1
  have qj : ∀ f ∈ Fs.filter (fun f => n' ≤ (Zqr f).sum),
      Zlq f≤(θ^ n')⁻¹*(θ/2)^(Zqr f).sum:=by
    intro f hf
    have hs:=(mem_filter.mp hf).2
    unfold Zlq
    have hθs:θ^ n'≤ θ^(Zqr f).sum:=pow_le_pow_right₀ hθ1 hs
    have e : (1 / 2 : ℝ) ^ (Zqr f).sum =
        (θ^(Zqr f).sum)⁻¹*(θ/2)^(Zqr f).sum:=by
      rw [div_pow,div_pow,one_pow]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hθs) (by positivity)
  calc _ ≤ ∑ f ∈ Fs.filter (fun f => n' ≤ (Zqr f).sum), (θ ^ n')⁻¹ * (θ / 2) ^ (Zqr f).sum :=
        sum_le_sum qj
    _ ≤ ∑ f ∈ box n K, (θ ^ n')⁻¹ * (θ / 2) ^ (Zqr f).sum := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro f hf; exact Zgm (mem_filter.mp hf).1
        · intro _ _ _; positivity
    _ = (θ^ n')⁻¹*(∑ a∈ range K,(θ/2)^(a+1))^ n:=by
        rw [← mul_sum]; congr 1
        simp_rw [Zd7]; exact Zix K (fun a=>(θ/2)^(a+1))
    _ ≤ (θ ^ n')⁻¹*(θ/(2- θ))^ n:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (sum_nonneg fun _ _=>by positivity)
        calc ∑ a ∈ range K, (θ / 2) ^ (a + 1) ≤ (θ / 2) / (1 - θ / 2) :=
                Zan (by positivity) (by linarith) K
            _= θ/(2- θ):=by field_simp
noncomputable def Zss (R:Finset ℕ) (w:ℕ→ ℝ) (n:ℕ) (f:Fin n→ ℕ):ℝ :=
 ∑ N∈ R.filter (fun N=>Zqb n N= Zqr f),w N
noncomputable def Zsm (R:Finset ℕ) (w:ℕ→ ℝ) (n' b:ℕ):ℝ :=
 ∑ N∈ R.filter (fun N=>N%2^ n'= b),w N
def Zs3 (n n':ℕ) (f:Fin n→ ℕ):Finset ℕ:=(range (2^ n')).filter (Zr5 n (Zqr f))
lemma Zl1 (R:Finset ℕ) (w:ℕ→ ℝ) {n':ℕ} (hn:1≤ n) (f:Fin n→ ℕ)
   (qcc:(Zqr f).sum+1≤ n') :
   Zss R w n f=∑ b∈ Zs3 n n' f,Zsm R w n' b:=by
 have h1:R.filter (fun N=>Zqb n N= Zqr f) =
      R.filter (fun N=>Zr5 n (Zqr f) (N%2^ n')):=by
   refine filter_congr fun N _=>?_
   rw [Zf2 hn (Zfg f) (Zke f),Zmt qcc]
 unfold Zss Zsm
 rw [h1,← sum_fiberwise_of_maps_to (s:=R.filter (fun N=>Zr5 n (Zqr f) (N%2^ n')))
   (t:=Zs3 n n' f) (g:=fun N=>N%2^ n')]
 · refine sum_congr rfl fun b hb=>?_
   have hb':=(mem_filter.mp hb).2
   rw [filter_filter]
   congr 1
   refine filter_congr fun N _=>?_
   constructor
   · exact fun h=>h.2
   · intro h; exact ⟨by rw [h]; exact hb',h⟩
 · intro N hN
   simp only [Zs3,mem_filter,mem_range]
   exact ⟨Nat.mod_lt _ (by positivity),(mem_filter.mp hN).2⟩
lemma Zda {n':ℕ} (f:Fin n→ ℕ) (qcc:(Zqr f).sum+1≤ n') :
  Zlq f=((Zs3 n n' f).card:ℝ)*(2:ℝ)^(1-(n':ℤ)):=by
 rw [Zs3,Zmd n (Zqr f) qcc,Zlq]
 set s:=(Zqr f).sum
 have e1:(((2^(n'-(s+1)):ℕ):ℝ))=(2:ℝ)^(((n'-(s+1):ℕ):ℤ)):=by
  push_cast; rw [zpow_natCast]
 have e2:(1/2:ℝ)^ s=(2:ℝ)^(-(s:ℤ)):=by
  rw [zpow_neg,zpow_natCast,one_div,inv_pow]
 rw [e1,e2,← zpow_add₀ two_ne_zero]
 congr 1
 push_cast [Nat.cast_sub qcc]
 ring
lemma Zjx (R : Finset ℕ) (w : ℕ → ℝ) {n' : ℕ} (hn : 1 ≤ n)
    (Fs:Finset (Fin n→ ℕ)) (hFs:∀ f∈ Fs,(Zqr f).sum+1≤ n') :
    ∑ f ∈ Fs, |Zss R w n f - Zlq f| ≤
      ∑ b∈(range (2^ n')).filter Odd,|Zsm R w n' b-(2:ℝ)^(1-(n':ℤ))| := by
 have qj : ∀ f ∈ Fs, |Zss R w n f - Zlq f| ≤
      ∑ b∈ Zs3 n n' f,|Zsm R w n' b-(2:ℝ)^(1-(n':ℤ))| := by
    intro f hf
    rw [Zl1 R w hn f (hFs f hf), Zda f (hFs f hf), ← nsmul_eq_mul,
      ← sum_const,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
 have qey:(Fs:Set (Fin n→ ℕ)).PairwiseDisjoint (Zs3 n n'):=by
    intro f _ f' _ qpa
    refine disjoint_left.mpr fun b hb hb'=>qpa ?_
    have h1:=(mem_filter.mp hb).2
    have h2:=(mem_filter.mp hb').2
    rw [← Zf2 hn (Zfg _) (Zke _)] at h1 h2
    exact Zch (h1.symm.trans h2)
 calc _ ≤ ∑ f ∈ Fs, ∑ b ∈ Zs3 n n' f, |Zsm R w n' b - (2 : ℝ) ^ (1 - (n' : ℤ))| :=
        sum_le_sum qj
    _ = ∑ b ∈ Fs.biUnion (Zs3 n n'), |Zsm R w n' b - (2 : ℝ) ^ (1 - (n' : ℤ))| :=
        (sum_biUnion qey).symm
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>abs_nonneg _)
        intro b hb
        obtain ⟨f,_,hb⟩:=mem_biUnion.mp hb
        simp only [Zs3,mem_filter] at hb
        exact mem_filter.mpr ⟨hb.1,Znw hn (Zfg f) (Zke f) hb.2⟩
lemma Zkx (R:Finset ℕ) (w:ℕ→ ℝ) (hw:∀ N∈ R,0≤ w N) (qg:∑ N∈ R,w N=1)
  (Fs:Finset (Fin n→ ℕ)):∑ f∈ Fs,Zss R w n f≤1:=by
 classical
 unfold Zss
 simp_rw [sum_filter]
 rw [sum_comm,← qg]
 refine sum_le_sum fun N hN=>?_
 rw [← sum_filter,sum_const,nsmul_eq_mul]
 have qbq:(Fs.filter (fun f=>Zqb n N= Zqr f)).card≤1 :=
  card_le_one.mpr fun f hf f' hf' =>
      Zch ((mem_filter.mp hf).2.symm.trans (mem_filter.mp hf').2)
 have:((Fs.filter (fun f=>Zqb n N= Zqr f)).card:ℝ)≤1:=by exact_mod_cast qbq
 nlinarith [hw N hN]
lemma Zj2 (R:Finset ℕ) (w:ℕ→ ℝ) (hw:∀ N∈ R,0≤ w N) (f:Fin n→ ℕ) :
 0≤ Zss R w n f:=sum_nonneg fun N hN=>hw N (mem_filter.mp hN).1
lemma Zcp (f:Fin n→ ℕ):0≤ Zlq f:=by unfold Zlq; positivity
lemma Zbm {c δ:ℝ} (qt:0 < c) (hδ0:0≤ δ) (hδ1:δ≤1) :
  1+ c* δ/2≤(1+ δ)^ c:=by
 rw [Real.rpow_def_of_pos (by linarith)]
 have h1:=Real.add_one_le_exp (Real.log (1+ δ)* c)
 have h2:=Real.one_sub_inv_le_log_of_pos (show 0 < 1+ δ by linarith)
 have h3:δ/2≤1-(1+ δ)⁻¹:=by
  rw [show 1-(1+ δ)⁻¹= δ/(1+ δ) by field_simp; ring]
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
 nlinarith
lemma Zn6 {c:ℝ} (qt:0 < c) (q4:c≤1) :
  let θ:=1+ c/4
  θ/((2- θ)* θ^(2+ c)) < 1:=by
 intro θ
 have hθ:0 < θ:=by positivity
 have h2θ:0 < 2- θ:=by simp only [θ]; linarith
 have qg5:θ^(2+ c)= θ^2* θ^ c:=by
  rw [Real.rpow_add hθ,Real.rpow_two]
 have qe9:=Zbm qt (show 0≤ c/4 by positivity) (by linarith)
 rw [div_lt_one (by positivity),qg5]
 simp only [θ] at qe9 ⊢
 have hc4:0 < c^2:=by positivity
 nlinarith [mul_le_mul_of_nonneg_left qe9 (show 0≤(2-(1+ c/4))*(1+ c/4)^2 by
  have:0 < 2-(1+ c/4):=by linarith
  positivity),sq_nonneg c,mul_pos hc4 qt]
lemma Ze7:∀ n:ℕ,n+2≤3*2^ n
 | 0=>by norm_num
 | n+1=>by
   have:=Ze7 n
   have:=Nat.one_le_two_pow (n:=n)
   rw [pow_succ]; omega
theorem Zrq : Zq1 := by
  intro c₀ hc₀
  set c:=min c₀ 1 with qc9
  have qt:0 < c:=lt_min hc₀ one_pos
  have q4:c≤1:=min_le_right _ _
  set θ:ℝ:=1+ c/4 with hθdef
  have hθ1:1≤ θ:=by simp only [θ]; linarith
  have hθ2:θ < 2:=by simp only [θ]; linarith
  have hθ0:0 < θ:=by linarith
  set γ:=θ^(2+ c) with hγ
  have hγ0:0 < γ:=Real.rpow_pos_of_pos hθ0 _
  set β:=θ/((2- θ)* γ) with hβ
  have hβ1:β < 1:=Zn6 qt q4
  have hβ0:0 < β:=div_pos hθ0 (mul_pos (by linarith) hγ0)
  set L := -Real.logb 2 β with hL
  have hL0:0 < L:=by
    have:=Real.logb_neg (by norm_num:(1:ℝ) < 2) hβ0 hβ1; simp only [L]; linarith
  refine ⟨5,min 1 L,lt_min one_pos hL0,?_⟩
  intro n n' qjy R w qa3 hw qg hD Fs
  set c₁:=min 1 L
  have qpt:c₁≤1:=min_le_left _ _
  have qp0:c₁≤ L:=min_le_right _ _
  have hX:0 < (2:ℝ)^(-(c₁* n)):=Real.rpow_pos_of_pos (by norm_num) _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have qfe : ∀ f ∈ Fs, |Zss R w 0 f - Zlq f| = 0 := by
     intro f _
     have h1:Zss R w 0 f=1:=by
        unfold Zss; rw [← qg]; congr 1
        exact filter_true_of_mem fun N _=>by simp [Zqb,Zqr]
     have h2:Zlq f=1:=by simp [Zlq,Zqr]
     rw [h1,h2]; simp
    have:∑ f∈ Fs,|Zss R w 0 f- Zlq f| = 0:=sum_eq_zero qfe
    unfold Zss at this; rw [this]; positivity
  have hn':2* n≤ n':=by
    have:(2:ℝ)* n≤ n':=le_trans (by nlinarith [hc₀]) qjy
    exact_mod_cast this
  set η:ℝ:=(1/2)^ n' with hη
  have hη2:(2:ℝ)^(-(n':ℤ))= η:=by
    rw [hη,zpow_neg,zpow_natCast,one_div,inv_pow]
  rw [hη2] at hD
  set ε:=(θ^ n')⁻¹*(θ/(2- θ))^ n with hε
  have qc5:∀ f:Fin n→ ℕ,¬ ((Zqr f).sum+1≤ n')↔ n'≤(Zqr f).sum:=by
    intro f; omega
  have hS1 : ∑ f ∈ Fs.filter (fun f => (Zqr f).sum + 1 ≤ n'),
     |Zss R w n f- Zlq f| ≤ η :=
    (Zjx R w hn _ fun f hf=>(mem_filter.mp hf).2).trans hD
  set S0:=(box n n').filter (fun f=>(Zqr f).sum+1≤ n') with q5
  have qhb:∑ f∈ S0,|Zss R w n f- Zlq f| ≤ η :=
    (Zjx R w hn _ fun f hf=>(mem_filter.mp hf).2).trans hD
  have hS0P:∑ f∈ S0,Zlq f- η≤∑ f∈ S0,Zss R w n f:=by
    have : ∑ f ∈ S0, (Zlq f - Zss R w n f) ≤ η :=
     le_trans (sum_le_sum fun f _=>(neg_sub (Zss R w n f) (Zlq f)) ▸
        neg_le_abs _) qhb
    rw [sum_sub_distrib] at this; linarith
  have hbox:∑ f∈ box n n',Zlq f=(1- η)^ n:=by
    simp_rw [Zlq,Zd7]
    rw [Zix n' (fun a=>(1/2:ℝ)^(a+1)),Zbw _ _ (by norm_num)]
    congr 1; rw [hη]; ring
  have hboxsplit:=sum_filter_add_sum_filter_not (box n n')
    (fun f=>(Zqr f).sum+1≤ n') Zlq
  have hboxlong : ∑ f ∈ (box n n').filter (fun f => ¬ ((Zqr f).sum + 1 ≤ n')),
     Zlq f≤ ε:=by
    have:=Zhv hθ1 hθ2 n' (box n n')
    simp_rw [← qc5] at this
    exact this
  have hbern : 1 - n * η ≤ (1 - η) ^ n := by
    have:=one_add_mul_le_pow (show (-2:ℝ) ≤ -η by
     have:η≤1:=pow_le_one₀ (by norm_num) (by norm_num); linarith) n
    simpa [sub_eq_add_neg,mul_neg] using this
  have hS0g:1- n* η- ε≤∑ f∈ S0,Zlq f:=by linarith
  set FL:=Fs.filter (fun f=>¬ ((Zqr f).sum+1≤ n')) with hFL
  have hFLg:∑ f∈ FL,Zlq f≤ ε:=by
    have:=Zhv hθ1 hθ2 n' Fs
    simp_rw [← qc5] at this
    exact this
  have qey:Disjoint FL S0:=by
    refine disjoint_left.mpr fun f hf hf'=>?_
    exact (mem_filter.mp hf).2 (mem_filter.mp hf').2
  have qll:=Zkx R w hw qg (FL∪ S0)
  rw [sum_union qey] at qll
  have hFL : ∑ f ∈ FL, |Zss R w n f - Zlq f| ≤
     ∑ f∈ FL,Zss R w n f+∑ f∈ FL,Zlq f:=by
    rw [← sum_add_distrib]
    refine sum_le_sum fun f _=>?_
    have h1:=Zj2 R w hw f
    have h2:=Zcp f
    rw [abs_le]; constructor <;> linarith
  have qj4:∑ f∈ Fs,|Zss R w n f- Zlq f| ≤ (n+2)* η+2* ε:=by
    rw [← sum_filter_add_sum_filter_not Fs (fun f=>(Zqr f).sum+1≤ n')]
    linarith
  have qol:η≤(1/4)^ n:=by
    rw [hη,show (1/4:ℝ)=(1/2)^2 by norm_num,← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn'
  have hn2 : ((n : ℝ) + 2) * (1 / 4) ^ n ≤ 3 * (1 / 2) ^ n := by
    have h1:(n:ℝ)+2≤3*2^ n:=by
     exact_mod_cast Ze7 n
    have h2:(1/4:ℝ)^ n=(1/2)^ n*(1/2)^ n:=by
     rw [← mul_pow]; norm_num
    rw [h2]
    have h3:(2:ℝ)^ n*(1/2)^ n=1:=by rw [← mul_pow]; norm_num
    have h4:0≤(1/2:ℝ)^ n:=by positivity
    nlinarith
  have hεle:ε≤ β^ n:=by
    have h1 : γ ^ n ≤ θ ^ n' := by
     have:=Real.rpow_le_rpow_of_exponent_le hθ1 (show (2+ c)* n≤(n':ℝ) from
        le_trans (by gcongr; exact min_le_left _ _) qjy)
     rwa [Real.rpow_mul hθ0.le,Real.rpow_natCast,Real.rpow_natCast] at this
    have qd:0 < γ^ n:=pow_pos hγ0 n
    have hq:0≤(θ/(2- θ))^ n:=pow_nonneg (div_nonneg hθ0.le (by linarith)) n
    calc ε=(θ/(2- θ))^ n*(θ^ n')⁻¹:=by rw [hε]; ring
     _≤(θ/(2- θ))^ n*(γ^ n)⁻¹:=mul_le_mul_of_nonneg_left (inv_anti₀ qd h1) hq
     _= β^ n:=by rw [hβ,div_mul_eq_div_div,div_pow (θ/(2- θ))]; ring
  have hβL : β ^ n = (2 : ℝ) ^ (-(L * n)) := by
    rw [hL, neg_mul, neg_neg, Real.rpow_mul (by norm_num),
     Real.rpow_logb (by norm_num) (by norm_num) hβ0,Real.rpow_natCast]
  have h2L : (2 : ℝ) ^ (-(L * n)) ≤ (2 : ℝ) ^ (-(c₁ * n)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
     have:=mul_le_mul_of_nonneg_right qp0 (Nat.cast_nonneg (α:=ℝ) n); linarith)
  have h21 : (1 / 2 : ℝ) ^ n ≤ (2 : ℝ) ^ (-(c₁ * n)) := by
    rw [show (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(1 * (n : ℝ))) by
     rw [one_mul,Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div,inv_pow]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
     have:=mul_le_mul_of_nonneg_right qpt (Nat.cast_nonneg (α:=ℝ) n); linarith)
  have hη0:0≤ η:=by positivity
  calc ∑ f ∈ Fs, |(∑ N ∈ R.filter (fun N => Zqb n N = Zqr f), w N) - Zlq f|
     = ∑ f∈ Fs,|Zss R w n f- Zlq f| := rfl
    _≤(n+2)* η+2* ε:=qj4
    _ ≤ 3 * (1 / 2) ^ n + 2 * β ^ n := by
        have:((n:ℝ)+2)* η≤(n+2)*(1/4)^ n :=
          mul_le_mul_of_nonneg_left qol (by positivity)
        linarith
    _≤5*(2:ℝ)^(-(c₁* n)):=by linarith
end TaoCollatz
end Tao_Prop19

section Tao_Chernoff
open Finset
namespace TaoCollatz
noncomputable def Gn (n:ℕ) (x:ℝ):ℝ:=Real.exp (-(x^2/ n))+ Real.exp (-x)
variable {n:ℕ}
lemma Zdc (Fs:Finset (Fin n→ ℕ)):∑ f∈ Fs,Zlq f≤1:=by
 set K:=Fs.sup (fun g=>univ.sup g)+1
 calc ∑ f∈ Fs,Zlq f≤∑ f∈ box n K,Zlq f :=
       sum_le_sum_of_subset_of_nonneg (fun f hf=>Zgm hf)
          fun _ _ _=>Zcp _
     _=(∑ a∈ range K,(1/2:ℝ)^(a+1))^ n:=by
       simp_rw [Zlq,Zd7]; exact Zix K (fun a=>(1/2:ℝ)^(a+1))
     _≤1:=by
       apply pow_le_one₀ (sum_nonneg fun _ _=>by positivity)
       have:=Zan (r:=1/2) (by norm_num) (by norm_num) K
       norm_num at this ⊢; linarith
lemma Zk7 {θ T : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2) (Fs : Finset (Fin n → ℕ))
    (P:(Fin n→ ℕ)→ Prop) [DecidablePred P]
    (hP:∀ f∈ Fs,P f→ θ^ T≤ θ^(Zqr f).sum) :
    ∑ f∈ Fs.filter P,Zlq f≤(θ^ T)⁻¹*(θ/(2- θ))^ n:=by
  set K:=Fs.sup (fun g=>univ.sup g)+1
  have hT:0 < θ^ T:=Real.rpow_pos_of_pos hθ0 T
  have qj : ∀ f ∈ Fs.filter P, Zlq f ≤ (θ ^ T)⁻¹ * (θ / 2) ^ (Zqr f).sum := by
    intro f hf
    obtain ⟨hf1,hf2⟩:=mem_filter.mp hf
    have h:=hP f hf1 hf2
    unfold Zlq
    have e : (1 / 2 : ℝ) ^ (Zqr f).sum =
        (θ^(Zqr f).sum)⁻¹*(θ/2)^(Zqr f).sum:=by
      rw [div_pow,div_pow,one_pow]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hT h) (by positivity)
  calc _ ≤ ∑ f ∈ Fs.filter P, (θ ^ T)⁻¹ * (θ / 2) ^ (Zqr f).sum := sum_le_sum qj
    _ ≤ ∑ f ∈ box n K, (θ ^ T)⁻¹ * (θ / 2) ^ (Zqr f).sum := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro f hf; exact Zgm (mem_filter.mp hf).1
        · intro _ _ _; positivity
    _ = (θ^ T)⁻¹*(∑ a∈ range K,(θ/2)^(a+1))^ n:=by
        rw [← mul_sum]; congr 1
        simp_rw [Zd7]; exact Zix K (fun a=>(θ/2)^(a+1))
    _ ≤ (θ ^ T)⁻¹*(θ/(2- θ))^ n:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (sum_nonneg fun _ _=>by positivity)
        calc ∑ a ∈ range K, (θ / 2) ^ (a + 1) ≤ (θ / 2) / (1 - θ / 2) :=
              Zan (by positivity) (by linarith) K
          _= θ/(2- θ):=by field_simp
lemma Ze4 {δ:ℝ} (h0:0≤ δ) (h1:δ≤1):δ/2≤ Real.log (1+ δ):=by
 have h2:=Real.one_sub_inv_le_log_of_pos (show 0 < 1+ δ by linarith)
 have h3:δ/2≤1-(1+ δ)⁻¹:=by
  rw [show 1-(1+ δ)⁻¹= δ/(1+ δ) by field_simp; ring]
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
 linarith
lemma Ze3 {x:ℝ} (h0:0≤ x) (h1:x≤1/2):Real.exp (-(2* x))≤1- x:=by
 have h2:=Real.add_one_le_exp (2* x)
 rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by linarith)]
 have:(1- x)⁻¹≤1+2* x:=by
  rw [inv_le_comm₀ (by linarith) (by linarith)]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith
 linarith
lemma Zf6 {δ lam : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (hl : 0 ≤ lam) (n : ℕ) :
    ((1+ δ)^ lam)⁻¹*(1/(1- δ^2))^ n≤ Real.exp (-(lam* δ/2)+2* n* δ^2):=by
  have hd2:0≤ δ^2:=sq_nonneg δ
  have qp3:δ^2≤1/2:=by nlinarith
  have hA:((1+ δ)^ lam)⁻¹≤ Real.exp (-(lam* δ/2)):=by
    rw [Real.exp_neg]
    apply inv_anti₀ (Real.exp_pos _)
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have:=Ze4 h0 (by linarith)
    nlinarith
  have hB : (1/(1- δ^2))^ n≤ Real.exp (2* n* δ^2):=by
    have h:=Ze3 hd2 qp3
    have h' : 1 / (1 - δ ^ 2) ≤ Real.exp (2 * δ ^ 2) := by
      rw [div_le_iff₀ (by linarith)]
      have:=Real.exp_pos (2* δ^2)
      calc (1 : ℝ) = Real.exp (2 * δ ^ 2) * Real.exp (-(2 * δ ^ 2)) := by
            rw [← Real.exp_add]; simp
        _≤ Real.exp (2* δ^2)*(1- δ^2):=mul_le_mul_of_nonneg_left h this.le
    calc (1 / (1 - δ ^ 2)) ^ n ≤ Real.exp (2 * δ ^ 2) ^ n :=
          pow_le_pow_left₀ (by rw [one_div]; exact inv_nonneg.mpr (by linarith)) h' n
      _= Real.exp (2* n* δ^2):=by rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.exp_add]
  have qd:0≤(1/(1- δ^2))^ n :=
    pow_nonneg (div_nonneg zero_le_one (by linarith)) n
  exact mul_le_mul hA hB qd (Real.exp_pos _).le
lemma Zf9 {lam:ℝ} (hl:0≤ lam) {n:ℕ} (hn:1≤ n) :
    ∃ δ:ℝ,0≤ δ∧ δ≤1/2∧ Real.exp (-(lam* δ/2)+2* n* δ^2)≤ Gn n (lam/8):=by
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  unfold Gn
  rcases le_or_gt lam (4* n) with h | h
  · refine ⟨lam/(8* n),by positivity,?_,?_⟩
    · rw [div_le_iff₀ (by positivity)]; linarith
    · have : -(lam*(lam/(8* n))/2)+2* n*(lam/(8* n))^2 ≤ -((lam/8)^2/ n):=by
       have e : -(lam*(lam/(8* n))/2)+2* n*(lam/(8* n))^2 = -(lam^2/(32* n)):=by
          field_simp; ring
       rw [e,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
       nlinarith [sq_nonneg lam]
      have:=Real.exp_le_exp.mpr this
      have:=Real.exp_pos (-(lam/8))
      linarith
  · refine ⟨1/2,by norm_num,le_rfl,?_⟩
    have : -(lam*(1/2)/2)+2* n*(1/2)^2 ≤ -(lam/8):=by nlinarith
    have:=Real.exp_le_exp.mpr this
    have:=Real.exp_pos (-((lam/8)^2/ n))
    linarith
lemma Zng (θ A:ℝ) (hθ:0 < θ) (h2:θ < 2) (n:ℕ) :
  ((θ^2)^ n* A)⁻¹*(θ/(2- θ))^ n= A⁻¹*(1/(θ*(2- θ)))^ n:=by
 have h2':2- θ≠0:=by linarith
 rw [mul_inv,mul_comm ((θ^2)^ n)⁻¹ A⁻¹,mul_assoc,← inv_pow,← mul_pow]
 congr 2; field_simp
lemma Zmy (ρ A:ℝ) (hρ:0 < ρ) (h2:ρ < 2) (n:ℕ) :
  ((ρ^2)^ n/ A)⁻¹*(ρ/(2- ρ))^ n= A*(1/(ρ*(2- ρ)))^ n:=by
 have h2':2- ρ≠0:=by linarith
 rw [inv_div,div_eq_mul_inv,mul_assoc,← inv_pow,← mul_pow]
 congr 2; field_simp
lemma Zct (x:ℝ):1≤ Gn 0 x:=by
 unfold Gn; simp; positivity
theorem Zec (Fs:Finset (Fin n→ ℕ)) {lam:ℝ} (hl:0≤ lam) :
   ∑ f∈ Fs.filter (fun f=>2*(n:ℝ)+ lam≤(Zqr f).sum),Zlq f ≤
     Gn n (lam/8):=by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 · exact le_trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
     fun _ _ _=>Zcp _).trans (Zdc Fs)) (Zct _)
 obtain ⟨δ,hδ0,hδ1,qg3⟩:=Zf9 hl hn
 set θ:=1+ δ
 have hθ0:0 < θ:=by simp only [θ]; linarith
 have hθ1:1≤ θ:=by simp only [θ]; linarith
 have hθ2:θ < 2:=by simp only [θ]; linarith
 have h:=Zk7 (T:=2* n+ lam) hθ0 hθ2 Fs
   (fun f=>2*(n:ℝ)+ lam≤(Zqr f).sum) (fun f _ hf=>by
     rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hθ1 hf)
 refine h.trans (le_trans (le_of_eq ?_) ((Zf6 hδ0 hδ1 hl n).trans qg3))
 rw [Real.rpow_add hθ0,Real.rpow_mul hθ0.le,Real.rpow_natCast,Real.rpow_two,
   Zng θ _ hθ0 hθ2 n]
 have e:1- δ^2= θ*(2- θ):=by simp only [θ]; ring
 rw [e]
theorem Zd2 (Fs:Finset (Fin n→ ℕ)) {lam:ℝ} (hl:0≤ lam) :
   ∑ f∈ Fs.filter (fun f=>((Zqr f).sum:ℝ)≤2* n- lam),Zlq f ≤
     Gn n (lam/8):=by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 · exact le_trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
     fun _ _ _=>Zcp _).trans (Zdc Fs)) (Zct _)
 obtain ⟨δ,hδ0,hδ1,qg3⟩:=Zf9 hl hn
 set ρ:=1- δ
 have hρ0:0 < ρ:=by simp only [ρ]; linarith
 have hρ1:ρ≤1:=by simp only [ρ]; linarith
 have hρ2:ρ < 2:=by linarith
 have h:=Zk7 (T:=2* n- lam) hρ0 hρ2 Fs
   (fun f=>((Zqr f).sum:ℝ)≤2* n- lam) (fun f _ hf=>by
     rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 hf)
 refine h.trans ?_
 have qbf:(ρ^(2*(n:ℝ)- lam))⁻¹*(ρ/(2- ρ))^ n =
     ρ^ lam*(1/(1- δ^2))^ n:=by
   rw [Real.rpow_sub hρ0,Real.rpow_mul hρ0.le,Real.rpow_natCast,Real.rpow_two,
     Zmy ρ _ hρ0 hρ2 n]
   have e:1- δ^2= ρ*(2- ρ):=by simp only [ρ]; ring
   rw [e]
 have qe6:ρ^ lam≤((1+ δ)^ lam)⁻¹:=by
   rw [← Real.inv_rpow (by linarith)]
   apply Real.rpow_le_rpow hρ0.le _ hl
   rw [le_inv_comm₀ hρ0 (by linarith)]
   · rw [inv_eq_one_div,le_div_iff₀ hρ0]; simp only [ρ]; nlinarith
 rw [qbf]
 refine le_trans ?_ ((Zf6 hδ0 hδ1 hl n).trans qg3)
 apply mul_le_mul_of_nonneg_right qe6
 apply pow_nonneg; rw [one_div]; apply inv_nonneg.mpr; nlinarith
end TaoCollatz
end Tao_Chernoff

section Tao_GeomSum
open Finset
namespace TaoCollatz
lemma Zen {ι κ:Type*} {h:ι→ ℝ} {g:κ→ ℝ} {a b:ℝ} (ha:HasSum h a)
 (hb:HasSum g b) (hs:Summable fun x:ι× κ=>h x.1* g x.2) :
 HasSum (fun x:ι× κ=>h x.1* g x.2) (a* b):=ha.mul hb hs
lemma Zf3 (n:ℕ):∀ (h:Fin n→ ℕ→ ℝ) (s:Fin n→ ℝ),
   (∀ i a,0≤ h i a)→(∀ i,HasSum (h i) (s i)) →
   HasSum (fun f:Fin n→ ℕ=>∏ i,h i (f i)) (∏ i,s i):=by
 induction n with
 | zero =>
   intro h s _ _
   simp only [Finset.univ_eq_empty,Finset.prod_empty]
   have:=hasSum_fintype (fun _:Fin 0→ ℕ=>(1:ℝ))
   simpa using this
 | succ n ih =>
   intro h s h0 hs
   have ih':HasSum (fun f:Fin n→ ℕ=>∏ i:Fin n,h i.succ (f i)) (∏ i:Fin n,s i.succ) :=
      ih (fun i=>h i.succ) (fun i=>s i.succ) (fun i a=>h0 i.succ a) (fun i=>hs i.succ)
   have qe4:Summable fun x:ℕ×(Fin n→ ℕ)=>h 0 x.1*∏ i:Fin n,h i.succ (x.2 i) :=
      Summable.mul_of_nonneg (f:=h 0) (g:=fun f:Fin n→ ℕ=>∏ i:Fin n,h i.succ (f i))
       (hs 0).summable ih'.summable (fun a=>h0 0 a) (fun f=>prod_nonneg fun i _=>h0 _ _)
   have hm:HasSum (fun x:ℕ×(Fin n→ ℕ)=>h 0 x.1*∏ i:Fin n,h i.succ (x.2 i))
       (s 0*∏ i:Fin n,s i.succ) :=
      Zen (h:=h 0) (g:=fun f:Fin n→ ℕ=>∏ i:Fin n,h i.succ (f i))
       (hs 0) ih' qe4
   rw [Fin.prod_univ_succ]
   rw [← Equiv.hasSum_iff (Fin.consEquiv fun _=>ℕ)]
   have key:((fun f:Fin (n+1)→ ℕ=>∏ i,h i (f i))∘(Fin.consEquiv fun _=>ℕ)) =
       fun x:ℕ×(Fin n→ ℕ)=>h 0 x.1*∏ i:Fin n,h i.succ (x.2 i):=by
      funext x
      simp only [Function.comp_apply,Fin.prod_univ_succ]
      rfl
   rw [key]
   exact hm
lemma Zax:HasSum (fun a:ℕ=>(1/2:ℝ)^(a+1)) 1:=by
 have:=hasSum_geometric_two.mul_left (1/2)
 simp only [mul_comm (1/2:ℝ),← pow_succ] at this
 simpa using this
lemma Zb8 {n:ℕ} (f:Fin n→ ℕ) :
  Zlq f=∏ i,(1/2:ℝ)^(f i+1):=by
 rw [Zlq,Zd7]
theorem Zcy (n:ℕ):HasSum (fun f:Fin n→ ℕ=>Zlq f) 1:=by
 have:=Zf3 n (fun _ a=>(1/2:ℝ)^(a+1)) (fun _=>1)
  (fun _ _=>by positivity) (fun _=>Zax)
 simp only [prod_const_one] at this
 simpa [Zb8] using this
lemma Zbk (n:ℕ):Summable (fun f:Fin n→ ℕ=>Zlq f) :=
 (Zcy n).summable
lemma Zh {n:ℕ} {F:(Fin n→ ℕ)→ ℝ} (C:ℝ)
  (hF:∀ f,‖F f‖≤ C* Zlq f):Summable F :=
 Summable.of_norm_bounded ((Zbk n).mul_left C) hF
lemma Zdq (n:ℕ) (Y:ZMod (3^ n)):0≤ Znm n Y :=
 tsum_nonneg fun f=>by split_ifs <;> [exact Zcp f; exact le_rfl]
lemma Zbp (n:ℕ) (Y:ZMod (3^ n)) :
  Summable (fun f:Fin n→ ℕ=>by
      classical exact if Zne n (Zqr f)= Y then Zlq f else 0) :=
 Zh 1 fun f=>by
  split_ifs
  · rw [Real.norm_eq_abs,abs_of_nonneg (Zcp f),one_mul]
  · simp [Zcp]
theorem Zgg (n:ℕ):∑ Y:ZMod (3^ n),Znm n Y=1:=by
 classical
 unfold Znm
 rw [← Summable.tsum_finsetSum fun Y _=>Zbp n Y]
 rw [← (Zcy n).tsum_eq]
 congr 1; funext f
 simp
lemma Zc7 (l₁ l₂:List ℕ) :
   Znz (l₁ ++ l₂)=3^ l₂.length* Znz l₁+2^ l₁.sum* Znz l₂:=by
 induction l₁ with
 | nil=>simp [Znz]
 | cons a l ih =>
   simp only [List.cons_append,Znz,List.length_append,ih,List.sum_cons,pow_add]
   ring
lemma Zls (k:ℕ):IsUnit (2:ZMod (3^ k)):=by
 have:Nat.Coprime 2 (3^ k):=Nat.Coprime.pow_right _ (by norm_num)
 simpa using (ZMod.unitOfCoprime 2 this).isUnit
lemma Zfe (n:ℕ) (l:List ℕ) :
  Zne n l*2^ l.sum=(Znz l:ZMod (3^ n)):=by
 unfold Zne
 rw [mul_assoc,ZMod.inv_mul_of_unit _ ((Zls n).pow _),mul_one]
lemma Zal {k:ℕ} (l₁ l₂:List ℕ) (hl₂:l₂.length= k) (n:ℕ)
  (hkn:k≤ n) :
  ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3^ k)) (Zne n (l₁ ++ l₂)) =
      Zne k l₂:=by
 have hu:=(Zls k).pow (l₁ ++ l₂).sum
 rw [← hu.mul_left_inj]
 have h1:=congrArg (ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3^ k))) (Zfe n (l₁ ++ l₂))
 rw [map_mul,map_pow,map_ofNat,map_natCast] at h1
 rw [h1,Zc7,hl₂,List.sum_append,pow_add]
 push_cast
 rw [show ((3:ZMod (3^ k))^ k)=0 by exact_mod_cast ZMod.natCast_self (3^ k),zero_mul,
  zero_add,← Zfe k l₂]
 ring
end TaoCollatz
end Tao_GeomSum

section Tao_Sections
open Finset
namespace TaoCollatz
def Zdx:Prop:=Zq1→ Zp8→ Zqj
def Zdv:Prop:=Zp0→ Zp8
theorem Zq (h5:Zdx) (h6:Zdv) (h7:Zp0) :
  TaoTheorem :=
 Zbh (Zdp (h5 Zrq (h6 h7)))
def Zeb:Prop :=
  ∀ k n:ℕ,(hkn:k≤ n)→∀ Y:ZMod (3^ k),
    Znm k Y=∑ Y'∈(univ:Finset (ZMod (3^ n))).filter
      (fun Y'=>ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3^ k)) Y'= Y),Znm n Y'
def Zhc : Prop :=
  ∀ A : ℝ,0 < A→∃ C:ℝ,∀ m n:ℕ,1≤ m→ m≤ n→(9/10:ℝ)* n≤ m →
    ∑ Y : ZMod (3 ^ n), |Znm n Y - (3 : ℝ) ^ ((m : ℤ) - n) *
      ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter (fun Y'=>Y'.val%3^ m= Y.val%3^ m),
        Znm n Y'| ≤ C*(m:ℝ)^(-A)
end TaoCollatz
end Tao_Sections

section Tao_Projection
open Finset
namespace TaoCollatz
lemma Zi4 {j k:ℕ} (g:Fin j→ ℕ) (h:Fin k→ ℕ) :
  (fun i=>Fin.append g h i+1)= Fin.append (fun i=>g i+1) (fun i=>h i+1):=by
 funext i
 refine Fin.addCases (fun a=>?_) (fun b=>?_) i
 · simp [Fin.append_left]
 · simp [Fin.append_right]
lemma Zfx {j k:ℕ} (g:Fin j→ ℕ) (h:Fin k→ ℕ) :
  Zqr (Fin.append g h)= Zqr g ++ Zqr h:=by
 unfold Zqr
 rw [Zi4,List.ofFn_fin_append]
lemma Zci {j k:ℕ} (g:Fin j→ ℕ) (h:Fin k→ ℕ) :
  Zlq (Fin.append g h)= Zlq g* Zlq h:=by
 unfold Zlq
 rw [Zfx,List.sum_append,pow_add]
open Classical in
lemma Zbe (k n:ℕ) (hkn:k≤ n) (Y:ZMod (3^ k)) :
    ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter
      (fun Y'=>ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3^ k)) Y'= Y),Znm n Y' =
    ∑' f:Fin n→ ℕ,if ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3^ k))
      (Zne n (Zqr f))= Y then Zlq f else 0:=by
  unfold Znm
  rw [← Summable.tsum_finsetSum fun Y' _=>Zbp n Y']
  congr 1; funext f
  by_cases h:ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3^ k)) (Zne n (Zqr f))= Y
  · rw [if_pos h,Finset.sum_eq_single (Zne n (Zqr f))]
    · rw [if_pos rfl]
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro hb; exact absurd (mem_filter.mpr ⟨mem_univ (Zne n (Zqr f)),h⟩) hb
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun Y' hY'=>?_
    rw [if_neg]
    rintro rfl
    exact h (mem_filter.mp hY').2
theorem Zdu:Zeb:=by
 classical
 intro k n hkn Y
 rw [Zbe k n hkn]
 obtain ⟨j,rfl⟩:∃ j,n= j+ k:=⟨n- k,by omega⟩
 set φ:(Fin k→ ℕ)→ ℝ:=fun h=>if Zne k (Zqr h)= Y then Zlq h else 0
    with hφ
 have hφs:HasSum φ (Znm k Y):=(Zbp k Y).hasSum
 have hφ0:∀ h,0≤ φ h:=fun h=>by
    simp only [φ]; split_ifs <;> [exact Zcp h; exact le_rfl]
 have qam:HasSum (fun x:(Fin j→ ℕ)×(Fin k→ ℕ)=>Zlq x.1* φ x.2)
     (1* Znm k Y) :=
    Zen (h:=fun g:Fin j→ ℕ=>Zlq g) (g:=φ) (Zcy j) hφs
     (Summable.mul_of_nonneg (f:=fun g:Fin j→ ℕ=>Zlq g) (g:=φ)
        (Zbk j) hφs.summable (fun g=>Zcp g) hφ0)
 rw [one_mul] at qam
 rw [← (Fin.appendEquiv j k).tsum_eq,← qam.tsum_eq]
 congr 1; funext x
 obtain ⟨g,h⟩:=x
 have e:(Fin.appendEquiv j k) (g,h)= Fin.append g h:=rfl
 simp only [φ]
 rw [e,Zfx,Zal _ _ (Zfg h) _ hkn,Zci]
 split_ifs <;> ring
end TaoCollatz
end Tao_Projection

section Tao_Lemma72
open Finset
namespace TaoCollatz
theorem Zbj {n:ℕ} {l₁ l₂:List ℕ} (q2:l₁.length= l₂.length)
  (qlk:∀ a∈ l₁,1≤ a) (qlp:∀ a∈ l₂,1≤ a) (qg:l₁.sum= l₂.sum)
  (h₁:Znz l₁ < 3^ n) (h₂:Znz l₂ < 3^ n)
  (qhc:Znz l₁ ≡ Znz l₂ [MOD 3^ n]):l₁= l₂ :=
 Zgw l₁ l₂ q2 qlk qlp (qhc.eq_of_lt_of_lt h₁ h₂) qg
lemma Zv (θ:ℝ) :
  ‖(1+ Complex.exp (((-2* Real.pi* θ:ℝ):ℂ)* Complex.I))/2‖^2 =
      Real.cos (Real.pi* θ)^2:=by
 rw [Complex.sq_norm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
 rw [Complex.normSq_apply]
 simp only [Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,Complex.one_re,
  Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
  Complex.I_re,Complex.I_im,Complex.normSq_ofNat]
 norm_num
 have h2:Real.cos (2* Real.pi* θ)=2* Real.cos (Real.pi* θ)^2-1:=by
  rw [show 2* Real.pi* θ=2*(Real.pi* θ) by ring,Real.cos_two_mul]
 have h3:Real.sin (2* Real.pi* θ)^2=1- Real.cos (2* Real.pi* θ)^2:=by
  rw [← Real.sin_sq_add_cos_sq (2* Real.pi* θ)]; ring
 nlinarith [h2,h3]
theorem Zh2 {θ ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100) (hθ:ε < |θ|)
  (hθ' : |θ| ≤ 1/2) :
  ‖(1+ Complex.exp (((-2* Real.pi* θ:ℝ):ℂ)* Complex.I))/2‖≤ Real.exp (-ε^3):=by
 have hpi:=Real.pi_pos
 have hpi3:3 < Real.pi:=Real.pi_gt_three
 have q4:Real.cos (Real.pi* θ)^2≤ Real.cos (Real.pi* ε)^2:=by
  rw [← Real.cos_abs (Real.pi* θ),abs_mul,abs_of_pos hpi]
  have h0:0≤ Real.cos (Real.pi * |θ|) :=
   Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [abs_nonneg θ],by nlinarith⟩
  have h1:Real.cos (Real.pi * |θ|)≤ Real.cos (Real.pi* ε) :=
   Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  exact pow_le_pow_left₀ h0 h1 2
 have hs:2* ε≤ Real.sin (Real.pi* ε):=by
  have:=Real.mul_le_sin (x:=Real.pi* ε) (by positivity) (by nlinarith)
  have e:2/ Real.pi*(Real.pi* ε)=2* ε:=by field_simp
  linarith
 have hc2:Real.cos (Real.pi* ε)^2≤1-4* ε^2:=by
  have:=Real.sin_sq_add_cos_sq (Real.pi* ε)
  nlinarith
 have hc3:1-4* ε^2≤ Real.exp (-ε^3)^2:=by
  rw [← Real.exp_nat_mul]
  have:=Real.add_one_le_exp (↑(2:ℕ) * -ε^3)
  push_cast at this ⊢
  nlinarith [pow_pos qb 3,pow_pos qb 2]
 have hsq:‖(1+ Complex.exp (((-2* Real.pi* θ:ℝ):ℂ)* Complex.I))/2‖^2 ≤
   Real.exp (-ε^3)^2:=by
  rw [Zv]; linarith
 exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by norm_num)).mp hsq
end TaoCollatz
end Tao_Lemma72

section Tao_Fourier
open Finset ComplexConjugate
namespace TaoCollatz
variable {n:ℕ}
noncomputable abbrev ψ3 (n:ℕ):AddChar (ZMod (3^ n)) ℂ:=ZMod.stdAddChar
noncomputable def Zs1 (h:ZMod (3^ n)→ ℂ) (ξ:ZMod (3^ n)):ℂ :=
 ∑ Y,h Y* ψ3 n (-(ξ* Y))
lemma Zlr:Fintype.card (ZMod (3^ n))=3^ n:=ZMod.card _
lemma Zjr (Y:ZMod (3^ n)) :
  ∑ ξ:ZMod (3^ n),ψ3 n (ξ* Y)= if Y=0 then (3^ n:ℂ) else 0:=by
 rw [AddChar.sum_mulShift Y (ZMod.isPrimitive_stdAddChar _)]
 split_ifs <;> simp
lemma Zpy (x:ZMod (3^ n)):ψ3 n (-x)= conj (ψ3 n x) :=
 AddChar.map_neg_eq_conj _ x
theorem Zk6 (h:ZMod (3^ n)→ ℂ) :
  ∑ ξ,‖Zs1 h ξ‖^2=3^ n*∑ Y,‖h Y‖^2:=by
 have key:∀ z:ℂ,(‖z‖:ℂ)^2= z* conj z:=fun z=>by
  rw [Complex.mul_conj,← Complex.sq_norm]; push_cast; rfl
 apply Complex.ofReal_injective
 push_cast
 simp_rw [key]
 unfold Zs1
 simp_rw [map_sum,map_mul,← Zpy,neg_neg,Finset.sum_mul,Finset.mul_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun Y _=>?_
 rw [Finset.sum_comm]
 have:∀ Y':ZMod (3^ n),∑ ξ:ZMod (3^ n),h Y* ψ3 n (-(ξ* Y))*(conj (h Y') *
   ψ3 n (ξ* Y'))= h Y* conj (h Y')*(if Y'- Y=0 then (3^ n:ℂ) else 0):=by
  intro Y'
  rw [← Zjr,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _=>?_
  rw [show ξ*(Y'- Y) = -(ξ* Y)+ ξ* Y' by ring,AddChar.map_add_eq_mul]
  ring
 simp_rw [this]
 rw [Finset.sum_eq_single Y]
 · simp; ring
 · intro Y' _ hY'; rw [if_neg (sub_ne_zero.mpr hY')]; simp
 · intro h; exact absurd (mem_univ Y) h
lemma Zao {m:ℕ} (ql:m≤ n) (Y Y':ZMod (3^ n)) :
    Y'.val%3^ m= Y.val%3^ m↔((3:ZMod (3^ n))^(n- m))*(Y'- Y)=0:=by
 have qog:3^ m∣3^ n:=pow_dvd_pow 3 ql
 set D:=Y'- Y
 have hR:((3:ZMod (3^ n))^(n- m))* D=0↔3^ m∣ D.val:=by
    have e:((3:ZMod (3^ n))^(n- m))* D=((3^(n- m)* D.val:ℕ):ZMod (3^ n)):=by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [e,ZMod.natCast_eq_zero_iff]
    have h3:3^(n- m)*3^ m=3^ n:=by rw [← pow_add,Nat.sub_add_cancel ql]
    constructor
    · intro h
      have h':3^(n- m)*3^ m∣3^(n- m)* D.val:=by rwa [h3]
      exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h'
    · intro h
      have h':3^(n- m)*3^ m∣3^(n- m)* D.val:=Nat.mul_dvd_mul_left _ h
      rwa [h3] at h'
 have hL:Y'.val%3^ m= Y.val%3^ m↔3^ m∣ D.val:=by
    rw [← ZMod.natCast_eq_natCast_iff',← ZMod.natCast_eq_zero_iff]
    have hc:∀ Z:ZMod (3^ n),((Z.val:ℕ):ZMod (3^ m))= ZMod.castHom qog _ Z:=by
      intro Z; rw [ZMod.castHom_apply,ZMod.cast_eq_val]
    rw [hc,hc,hc D,map_sub,sub_eq_zero]
 rw [hL,hR]
lemma Zbu {b k K:ℕ} (hb:0 < b) (hkK:k≤ K) :
    ((range (b^ K)).filter (fun v=>b^ k∣ v)).card= b^(K- k):=by
 have hK:b^ K= b^ k* b^(K- k):=by rw [← pow_add,Nat.add_sub_cancel' hkK]
 have qd:0 < b^ k:=by positivity
 have:(range (b^ K)).filter (fun v=>b^ k∣ v) =
      (range (b^(K- k))).image (fun t=>b^ k* t):=by
    ext v
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hv,t,rfl⟩
      refine ⟨t,?_,rfl⟩
      rw [hK] at hv; exact Nat.lt_of_mul_lt_mul_left hv
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by rw [hK]; exact Nat.mul_lt_mul_of_pos_left ht qd,dvd_mul_right _ _⟩
 rw [this,card_image_of_injective _ (fun t t' h=>Nat.eq_of_mul_eq_mul_left qd h),
    card_range]
lemma Zav (N:ℕ) [NeZero N] (P:ℕ→ Prop) [DecidablePred P] :
    ((univ:Finset (ZMod N)).filter (fun u=>P u.val)).card=((range N).filter P).card:=by
  refine card_bij (fun u _=>u.val) (fun u hu=>?_) (fun u _ u' _ h=>ZMod.val_injective N h)
    (fun v hv=>?_)
  · simp only [mem_filter,mem_univ,true_and] at hu
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt u),hu⟩
  · obtain ⟨hv1,hv2⟩:=mem_filter.mp hv
    refine ⟨(v:ZMod N),?_,?_⟩
    · simp only [mem_filter,mem_univ,true_and]
      rwa [ZMod.val_cast_of_lt (mem_range.mp hv1)]
    · exact ZMod.val_cast_of_lt (mem_range.mp hv1)
lemma Zfb {m:ℕ} (ql:m≤ n) (ξ:ZMod (3^ n)) :
    ((univ:Finset (ZMod (3^ n))).filter (fun s=>(3:ZMod (3^ n))^(n- m)* s= ξ)).card =
      if (3:ZMod (3^ n))^ m* ξ=0 then 3^(n- m) else 0:=by
  have h3:(3:ZMod (3^ n))^ m*(3:ZMod (3^ n))^(n- m)=0:=by
    rw [← pow_add,Nat.add_sub_cancel' ql]
    exact_mod_cast ZMod.natCast_self (3^ n)
  split_ifs with hξ
  ·
    have qkd:∀ u:ZMod (3^ n),(3:ZMod (3^ n))^(n- m)* u=0↔3^ m∣ u.val:=by
      intro u
      have:=Zao ql 0 u
      simp only [ZMod.val_zero,Nat.zero_mod,sub_zero] at this
      rw [← this,Nat.dvd_iff_mod_eq_zero]
    have qn7:3^(n- m)∣ ξ.val:=by
      have:=Zao (n:=n) (m:=n- m) (Nat.sub_le n m) 0 ξ
      simp only [ZMod.val_zero,Nat.zero_mod,sub_zero,Nat.sub_sub_self ql] at this
      rw [Nat.dvd_iff_mod_eq_zero,this]; exact hξ
    obtain ⟨t,ht⟩:=qn7
    set s₀:ZMod (3^ n):=(t:ZMod (3^ n))
    have hs₀:(3:ZMod (3^ n))^(n- m)* s₀= ξ:=by
      rw [← ZMod.natCast_zmod_val ξ,ht]; push_cast; rfl
    have qgm:(univ:Finset (ZMod (3^ n))).filter
        (fun s=>(3:ZMod (3^ n))^(n- m)* s= ξ) =
        ((univ:Finset (ZMod (3^ n))).filter (fun u=>3^ m∣ u.val)).map
          (addLeftEmbedding s₀):=by
      ext s
      simp only [mem_filter,mem_univ,true_and,mem_map,addLeftEmbedding_apply]
      constructor
      · intro hs
        refine ⟨s- s₀,?_,by ring⟩
        rw [← qkd,mul_sub,hs,hs₀,sub_self]
      · rintro ⟨u,hu,rfl⟩
        rw [mul_add,hs₀,(qkd u).mpr hu,add_zero]
    rw [qgm,card_map,Zav,Zbu (by norm_num) ql]
  · rw [card_eq_zero,filter_eq_empty_iff]
    intro s _ hs
    apply hξ
    rw [← hs,← mul_assoc,h3,zero_mul]
noncomputable def Ztb (m:ℕ) (h:ZMod (3^ n)→ ℂ) (Y:ZMod (3^ n)):ℂ :=
 (3:ℂ)^((m:ℤ)- n) *
  ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter (fun Y'=>Y'.val%3^ m= Y.val%3^ m),h Y'
lemma Zee {m:ℕ} (ql:m≤ n) (Y Y':ZMod (3^ n)) :
  (if Y'.val%3^ m= Y.val%3^ m then (1:ℂ) else 0) =
      (3^ n:ℂ)⁻¹*∑ s:ZMod (3^ n),ψ3 n (s*((3:ZMod (3^ n))^(n- m)*(Y'- Y))):=by
 rw [Zjr]
 by_cases hc:Y'.val%3^ m= Y.val%3^ m
 · rw [if_pos hc,if_pos ((Zao ql Y Y').mp hc),
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
 · rw [if_neg hc,if_neg (fun h=>hc ((Zao ql Y Y').mpr h)),mul_zero]
theorem Zn0 {m:ℕ} (ql:m≤ n) (h:ZMod (3^ n)→ ℂ) (ξ:ZMod (3^ n)) :
    Zs1 (Ztb m h) ξ= if (3:ZMod (3^ n))^ m* ξ=0 then Zs1 h ξ else 0:=by
  set c:ZMod (3^ n):=(3:ZMod (3^ n))^(n- m) with hc
  have step1 : Zs1 (Ztb m h) ξ = (3 : ℂ) ^ ((m : ℤ) - n) * (3 ^ n : ℂ)⁻¹ *
      ∑ Y':ZMod (3^ n),h Y'*∑ s:ZMod (3^ n),
        ψ3 n (s* c* Y')*∑ Y:ZMod (3^ n),ψ3 n (Y*(-(s* c+ ξ))):=by
    unfold Zs1 Ztb
    simp_rw [Finset.sum_filter]
    have e : ∀ Y Y' : ZMod (3 ^ n), (if Y'.val % 3 ^ m = Y.val % 3 ^ m then h Y' else 0) =
        h Y'*((3^ n:ℂ)⁻¹*∑ s:ZMod (3^ n),ψ3 n (s*(c*(Y'- Y)))):=by
      intro Y Y'
      rw [← Zee ql Y Y']; split_ifs <;> simp
    simp_rw [e]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y' _=>?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _=>?_
    refine Finset.sum_congr rfl fun Y _=>?_
    have : ψ3 n (s * (c * (Y' - Y))) * ψ3 n (-(ξ * Y)) = ψ3 n (s * c * Y') *
        ψ3 n (Y*(-(s* c+ ξ))):=by
      rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]; congr 1; ring
    calc (3 : ℂ) ^ ((m : ℤ) - n) * (h Y' * ((3 ^ n : ℂ)⁻¹ * ψ3 n (s * (c * (Y' - Y))))) *
          ψ3 n (-(ξ* Y))
        = (3 : ℂ) ^ ((m : ℤ) - n) * (3 ^ n : ℂ)⁻¹ * h Y' *
            (ψ3 n (s*(c*(Y'- Y)))* ψ3 n (-(ξ* Y))):=by ring
      _= _:=by rw [this]; ring
  have step2:∀ Y':ZMod (3^ n),(∑ s:ZMod (3^ n),
      ψ3 n (s* c* Y')*∑ Y:ZMod (3^ n),ψ3 n (Y*(-(s* c+ ξ)))) =
      (3 ^ n : ℂ) * ((univ.filter (fun s : ZMod (3 ^ n) => c * s = -ξ)).card : ℂ) *
        ψ3 n (-(ξ* Y')):=by
    intro Y'
    simp_rw [Zjr]
    rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _=>?_
    by_cases hs:c* s = -ξ
    · have h1 : -(s* c+ ξ)=0:=by rw [mul_comm s c,hs]; ring
      have h2:s* c* Y' = -(ξ* Y'):=by rw [mul_comm s c,hs]; ring
      rw [if_pos h1,if_pos hs,h2]; push_cast; ring
    · have h1:¬ (-(s* c+ ξ)=0):=by
        intro h; apply hs; rw [mul_comm]; linear_combination (-1:ZMod (3^ n))* h
      rw [if_neg h1,if_neg hs]; simp
  rw [step1]
  simp_rw [step2]
  have qfv:=Zfb (n:=n) ql (-ξ)
  have e0:(3:ZMod (3^ n))^ m * -ξ = -((3:ZMod (3^ n))^ m* ξ):=by ring
  simp only [e0,neg_eq_zero,← hc] at qfv
  rw [qfv]
  unfold Zs1
  split_ifs with hξ
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y' _=>?_
    have e3:(3:ℂ)^((m:ℤ)- n)*(3^ n:ℂ)⁻¹*((3^ n:ℂ)*((3^(n- m):ℕ):ℂ))=1:=by
      push_cast
      rw [← zpow_natCast (3:ℂ) (n- m),Nat.cast_sub ql]
      field_simp
      rw [← zpow_add₀ (by norm_num)]
      ring_nf; simp
    calc (3 : ℂ) ^ ((m : ℤ) - n) * (3 ^ n : ℂ)⁻¹ *
          (h Y'*((3^ n:ℂ)*((3^(n- m):ℕ):ℂ)* ψ3 n (-(ξ* Y'))))
        = ((3 : ℂ) ^ ((m : ℤ) - n) * (3 ^ n : ℂ)⁻¹ * ((3 ^ n : ℂ) * ((3 ^ (n - m) : ℕ) : ℂ))) *
            (h Y'* ψ3 n (-(ξ* Y'))):=by ring
      _= h Y'* ψ3 n (-(ξ* Y')):=by rw [e3,one_mul]
  · simp
lemma Zom (h g:ZMod (3^ n)→ ℂ) (ξ:ZMod (3^ n)) :
  Zs1 (fun Y=>h Y- g Y) ξ= Zs1 h ξ- Zs1 g ξ:=by
 unfold Zs1; rw [← Finset.sum_sub_distrib]; congr 1; funext Y; ring
theorem Ze8 {m:ℕ} (ql:m≤ n) (h:ZMod (3^ n)→ ℂ) :
  ∑ Y,‖h Y- Ztb m h Y‖ ≤
    Real.sqrt (∑ ξ∈(univ:Finset (ZMod (3^ n))).filter
        (fun ξ=>(3:ZMod (3^ n))^ m* ξ≠0),‖Zs1 h ξ‖^2):=by
 set r:ZMod (3^ n)→ ℂ:=fun Y=>h Y- Ztb m h Y with hr
 have qk9:∀ ξ,Zs1 r ξ= if (3:ZMod (3^ n))^ m* ξ=0 then 0 else Zs1 h ξ:=by
  intro ξ; rw [hr,Zom,Zn0 ql]; split_ifs <;> ring
 have hpl:=Zk6 r
 have qg:∑ ξ,‖Zs1 r ξ‖^2=∑ ξ∈(univ:Finset (ZMod (3^ n))).filter
    (fun ξ=>(3:ZMod (3^ n))^ m* ξ≠0),‖Zs1 h ξ‖^2:=by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ξ _=>?_
  rw [qk9]; split_ifs <;> simp_all
 have hcs:(∑ Y,‖r Y‖)^2≤(3^ n:ℝ)*∑ Y,‖r Y‖^2:=by
  have:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset (ZMod (3^ n))) (fun _=>(1:ℝ))
    (fun Y=>‖r Y‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Zlr,
    nsmul_eq_mul,mul_one] at this
  push_cast at this; linarith
 rw [← qg,hpl]
 apply Real.le_sqrt_of_sq_le
 exact hcs
end TaoCollatz
end Tao_Fourier

section Tao_Telescope
open Finset
namespace TaoCollatz
noncomputable def Zsv {n:ℕ} (m:ℕ) (q:ZMod (3^ n)→ ℝ) (Y:ZMod (3^ n)):ℝ :=
 (3:ℝ)^((m:ℤ)- n) *
  ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter (fun Y'=>Y'.val%3^ m= Y.val%3^ m),q Y'
noncomputable def Zs4 {n:ℕ} (m:ℕ) (q:ZMod (3^ n)→ ℝ):ℝ :=
 ∑ Y,|q Y- Zsv m q Y|
lemma Zjz:Zp8↔∀ A:ℝ,0 < A→∃ C:ℝ,∀ m n:ℕ,1≤ m→ m≤ n →
 Zs4 m (Znm n)≤ C*(m:ℝ)^(-A):=Iff.rfl
lemma Zcj:Zhc↔∀ A:ℝ,0 < A→∃ C:ℝ,∀ m n:ℕ,1≤ m→ m≤ n →
 (9/10:ℝ)* n≤ m→ Zs4 m (Znm n)≤ C*(m:ℝ)^(-A):=Iff.rfl
lemma Zdw {B k K r:ℕ} (hB:0 < B) (hkK:k≤ K) (hr:r < B^ k) :
    ((range (B^ K)).filter (fun b=>b% B^ k= r)).card= B^(K- k):=by
   have hK:B^ K= B^(K- k)* B^ k:=by rw [← pow_add,Nat.sub_add_cancel hkK]
   have qd:0 < B^ k:=by positivity
   have:(range (B^ K)).filter (fun b=>b% B^ k= r) =
      (range (B^(K- k))).image (fun q=>q* B^ k+ r):=by
    ext b
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hb,hbr⟩
      refine ⟨b/ B^ k,?_,?_⟩
      · rw [Nat.div_lt_iff_lt_mul qd,← hK]; exact hb
      · have:=Nat.div_add_mod b (B^ k); rw [hbr] at this; linarith
    · rintro ⟨q,hq,rfl⟩
      refine ⟨?_,?_⟩
      · rw [hK]
        have:q+1≤ B^(K- k):=hq
        nlinarith
      · rw [Nat.mul_comm,Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
   rw [this,card_image_of_injective _ (fun q q' h=>by
    simpa [Nat.mul_right_cancel_iff qd] using h),card_range]
lemma Zd9 {n e r:ℕ} (hen:e≤ n) (hr:r < 3^ e) :
  ((univ:Finset (ZMod (3^ n))).filter (fun Y=>Y.val%3^ e= r)).card=3^(n- e):=by
 have h:=Zav (3^ n) (fun v=>v%3^ e= r)
 rw [h,Zdw (by norm_num) hen hr]
lemma Zbc {m n:ℕ} (ql:m≤ n) :
  (3:ℝ)^((m:ℤ)- n)*((3^(n- m):ℕ):ℝ)=1:=by
 push_cast
 rw [← zpow_natCast (3:ℝ) (n- m),Nat.cast_sub ql,← zpow_add₀ (by norm_num)]
 simp
lemma Zoo {n m:ℕ} (ql:m≤ n) (q:ZMod (3^ n)→ ℝ) :
  ∑ Y,Zsv m q Y=∑ Y,q Y:=by
 unfold Zsv
 rw [← Finset.mul_sum]
 simp_rw [Finset.sum_filter]
 rw [Finset.sum_comm]
 have:∀ Y':ZMod (3^ n),∑ Y:ZMod (3^ n),
      (if Y'.val%3^ m= Y.val%3^ m then q Y' else 0)=((3^(n- m):ℕ):ℝ)* q Y':=by
  intro Y'
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  congr 2
  have:=Zd9 (n:=n) ql (Nat.mod_lt Y'.val (by positivity:0 < 3^ m))
  rw [← this]; congr 1; ext Y; simp [eq_comm]
 simp_rw [this,← Finset.mul_sum,← mul_assoc,Zbc ql,one_mul]
lemma Zje {n m:ℕ} {q:ZMod (3^ n)→ ℝ} (hq:∀ Y,0≤ q Y) (Y:ZMod (3^ n)) :
  0≤ Zsv m q Y :=
 mul_nonneg (zpow_nonneg (by norm_num) _) (sum_nonneg fun _ _=>hq _)
lemma Zer {n m:ℕ} (ql:m≤ n) {q:ZMod (3^ n)→ ℝ} (hq:∀ Y,0≤ q Y) :
  Zs4 m q≤2*∑ Y,q Y:=by
 unfold Zs4
 calc ∑ Y,|q Y- Zsv m q Y| ≤ ∑ Y,(q Y+ Zsv m q Y):=by
       refine sum_le_sum fun Y _=>?_
       rw [abs_le]; constructor <;> linarith [hq Y,Zje (m:=m) hq Y]
  _=2*∑ Y,q Y:=by rw [sum_add_distrib,Zoo ql]; ring
lemma Zap {n m:ℕ} (ql:m≤ n):Zs4 m (Znm n)≤2:=by
 have:=Zer ql (Zdq n)
 rwa [Zgg,mul_one] at this
section split
variable {m m' n:ℕ}
lemma Zjq (qk:m'≤ n) (Y:ZMod (3^ n)) :
  (ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m')) Y).val= Y.val%3^ m':=by
 rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
lemma Zfc (qk:m'≤ n) (Y Y':ZMod (3^ n)) :
  ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m')) Y' =
      ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m')) Y↔ Y'.val%3^ m'= Y.val%3^ m':=by
 rw [← Zjq qk,← Zjq qk]
 exact (ZMod.val_injective _).eq_iff.symm
lemma Zei (qbk:m≤ m') (qk:m'≤ n) (Y:ZMod (3^ n)) :
  (ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m')) Y).val%3^ m= Y.val%3^ m:=by
 rw [Zjq qk,Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 qbk)]
lemma Zfz (qk:m'≤ n) (Y:ZMod (3^ n)) :
  Zsv m' (Znm n) Y=(3:ℝ)^((m':ℤ)- n) *
      Znm m' (ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m')) Y):=by
 unfold Zsv
 rw [Zdu m' n qk]
 congr 2
 ext Y'
 simp only [mem_filter,mem_univ,true_and]
 exact (Zfc qk Y Y').symm
lemma Ze6 (qbk:m≤ m') (qk:m'≤ n) (Y:ZMod (3^ n)) :
    Zsv m (Znm n) Y=(3:ℝ)^((m':ℤ)- n) *
      Zsv m (Znm m') (ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m')) Y):=by
  classical
  set π:=ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m'))
  unfold Zsv
  have hz:(3:ℝ)^((m:ℤ)- n)=(3:ℝ)^((m':ℤ)- n)*(3:ℝ)^((m:ℤ)- m'):=by
    rw [← zpow_add₀ (by norm_num)]; ring_nf
  rw [hz,mul_assoc]
  congr 2
  simp_rw [Zdu m' n qk]
  have ql8:∀ Y'∈(univ:Finset (ZMod (3^ n))).filter
      (fun Y'=>Y'.val%3^ m= Y.val%3^ m),
      π Y'∈(univ:Finset (ZMod (3^ m'))).filter
        (fun Z=>Z.val%3^ m=(π Y).val%3^ m):=by
    intro Y' hY'
    simp only [mem_filter,mem_univ,true_and] at hY' ⊢
    rw [Zei qbk qk,Zei qbk qk,hY']
  rw [← Finset.sum_fiberwise_of_maps_to ql8]
  refine Finset.sum_congr rfl fun Z hZ=>?_
  congr 1
  ext Y'
  simp only [mem_filter,mem_univ,true_and] at hZ ⊢
  constructor
  · rintro ⟨_,h⟩; exact h
  · intro h
    refine ⟨?_,h⟩
    rw [← Zei qbk qk Y',h,hZ,Zei qbk qk]
lemma Zds (qk:m'≤ n) (F:ZMod (3^ m')→ ℝ) :
    ∑ Y:ZMod (3^ n),F (ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m')) Y) =
      ((3^(n- m'):ℕ):ℝ)*∑ Z,F Z:=by
 classical
 set π:=ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m'))
 rw [← Finset.sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=π)
    (fun _ _=>mem_univ _),Finset.mul_sum]
 refine Finset.sum_congr rfl fun Z _=>?_
 have e:∀ Y∈(univ:Finset (ZMod (3^ n))).filter (fun Y=>π Y= Z),F (π Y)= F Z:=by
    intro Y hY; rw [(mem_filter.mp hY).2]
 rw [Finset.sum_congr rfl e,Finset.sum_const,nsmul_eq_mul]
 congr 2
 rw [← Zd9 (n:=n) qk (ZMod.val_lt Z)]
 congr 1; ext Y
 simp only [mem_filter,mem_univ,true_and]
 rw [← Zjq qk]
 exact ⟨fun h=>by rw [h],fun h=>ZMod.val_injective _ h⟩
theorem Zm8 (qbk:m≤ m') (qk:m'≤ n) :
  Zs4 m (Znm n)≤ Zs4 m' (Znm n)+ Zs4 m (Znm m'):=by
 set π:=ZMod.castHom (pow_dvd_pow 3 qk) (ZMod (3^ m'))
 have h2:∑ Y,|Zsv m' (Znm n) Y- Zsv m (Znm n) Y| = Zs4 m (Znm m'):=by
  simp_rw [Zfz qk,Ze6 qbk qk,← mul_sub,abs_mul,
   abs_of_pos (zpow_pos (by norm_num:(0:ℝ) < 3) _),← Finset.mul_sum]
  rw [Zds qk (fun Z => |Znm m' Z- Zsv m (Znm m') Z|),
   ← mul_assoc,Zbc qk,one_mul]
  rfl
 unfold Zs4 at h2 ⊢
 rw [← h2,← Finset.sum_add_distrib]
 refine sum_le_sum fun Y _=>?_
 calc |Znm n Y- Zsv m (Znm n) Y|
   = |(Znm n Y- Zsv m' (Znm n) Y) +
         (Zsv m' (Znm n) Y- Zsv m (Znm n) Y)| := by ring_nf
  _≤ _:=abs_add_le _ _
end split
theorem Zcq (h : Zhc) : Zp8 := by
  rw [Zjz]
  rw [Zcj] at h
  intro A hA
  obtain ⟨C,hC⟩:=h A hA
  set ρ:ℝ:=(19/20:ℝ)^ A with hρ
  have hρ1:ρ < 1:=Real.rpow_lt_one (by norm_num) (by norm_num) hA
  have hρ0:0≤ ρ:=Real.rpow_nonneg (by norm_num) _
  set D:ℝ := |C| / (1- ρ) with hD
  have hD0:0≤ D:=div_nonneg (abs_nonneg _) (by linarith)
  set B:ℝ := |C| + D+2*20^ A with hB
  have hD1:D*(1- ρ) = |C| := by rw [hD]; field_simp [show (1- ρ)≠0 by linarith]
  have rp:∀ x:ℕ,0≤(x:ℝ)^(-A):=fun x=>Real.rpow_nonneg (Nat.cast_nonneg _) _
  have key : ∀ n m : ℕ, 1 ≤ m → m ≤ n →
      Zs4 m (Znm n)≤ B*(m:ℝ)^(-A)- D*(n:ℝ)^(-A):=by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro m hm1 ql
    have qbr:(0:ℝ) < m:=by exact_mod_cast hm1
    have hnm:(n:ℝ)^(-A)≤(m:ℝ)^(-A) :=
      Real.rpow_le_rpow_of_nonpos qbr (by exact_mod_cast ql) (by linarith)
    by_cases qcn:9* n≤10* m
    · have h1:=hC m n hm1 ql (by
        have:((9* n:ℕ):ℝ)≤((10* m:ℕ):ℝ):=by exact_mod_cast qcn
        push_cast at this; linarith)
      have h2:C*(m:ℝ)^(-A) ≤ |C| * (m:ℝ)^(-A) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (rp m)
      have h3:D*(n:ℝ)^(-A)≤ D*(m:ℝ)^(-A):=mul_le_mul_of_nonneg_left hnm hD0
      have h4:0≤2*20^ A*(m:ℝ)^(-A) :=
        mul_nonneg (by positivity) (rp m)
      nlinarith
    by_cases q3:n < 20
    · have h1:=Zap (n:=n) ql
      have qpu:(m:ℝ)≤20:=by exact_mod_cast (by omega:m≤20)
      have h2:(20:ℝ)^(-A)≤(m:ℝ)^(-A) :=
        Real.rpow_le_rpow_of_nonpos qbr qpu (by linarith)
      have h3:(20:ℝ)^ A*(20:ℝ)^(-A)=1:=by
        rw [← Real.rpow_add (by norm_num)]; simp
      have h4:D*(n:ℝ)^(-A)≤ D*(m:ℝ)^(-A):=mul_le_mul_of_nonneg_left hnm hD0
      have h5:2≤2*20^ A*(m:ℝ)^(-A):=by
        have:0≤(20:ℝ)^ A:=by positivity
        nlinarith
      have h6:0 ≤ |C| * (m:ℝ)^(-A):=mul_nonneg (abs_nonneg _) (rp m)
      nlinarith
    push Not at qcn q3
    set n₁:=(9* n+9)/10 with hn₁
    have qg6:n₁ < n:=by omega
    have qkl:m≤ n₁:=by omega
    have ql7:9* n≤10* n₁:=by omega
    have h19:20* n₁≤19* n:=by omega
    have hIH:=ih n₁ qg6 m hm1 qkl
    have hR:=hC n₁ n (by omega) qg6.le (by
      have:((9* n:ℕ):ℝ)≤((10* n₁:ℕ):ℝ):=by exact_mod_cast ql7
      push_cast at this; linarith)
    have qac:=Zm8 qkl qg6.le
    have qk3:(0:ℝ) < n₁:=by exact_mod_cast (by omega:0 < n₁)
    have hρn : (n : ℝ) ^ (-A) ≤ ρ * (n₁ : ℝ) ^ (-A) := by
      have qh:(20/19:ℝ)* n₁≤ n:=by
        have:((20* n₁:ℕ):ℝ)≤((19* n:ℕ):ℝ):=by exact_mod_cast h19
        push_cast at this; linarith
      calc (n : ℝ) ^ (-A) ≤ ((20 / 19 : ℝ) * n₁) ^ (-A) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) qh (by linarith)
        _ = ρ * (n₁ : ℝ) ^ (-A) := by
            rw [Real.mul_rpow (by norm_num) qk3.le, hρ, Real.rpow_neg (by norm_num),
              ← Real.inv_rpow (by norm_num)]
            norm_num
    have hCn:C*(n₁:ℝ)^(-A) ≤ |C| * (n₁:ℝ)^(-A) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (rp n₁)
    have qb3 : |C| * (n₁:ℝ)^(-A)+ D*(n:ℝ)^(-A)≤ D*(n₁:ℝ)^(-A):=by
      rw [← hD1]
      have:=mul_le_mul_of_nonneg_left hρn hD0
      nlinarith
    linarith
  refine ⟨B,fun m n hm1 ql=>?_⟩
  have:=key n m hm1 ql
  have:0≤ D*(n:ℝ)^(-A):=mul_nonneg hD0 (rp n)
  linarith
end TaoCollatz
end Tao_Telescope

section Tao_Sec6Event
open Finset
namespace TaoCollatz
variable {n:ℕ}
def Zpw (f:Fin n→ ℕ):List ℕ:=(Zqr f).reverse
lemma Zfm (f:Fin n→ ℕ):(Zpw f).length= n:=by
 simp [Zpw,Zfg]
lemma Zjb (f:Fin n→ ℕ):(Zpw f).sum=(Zqr f).sum:=List.sum_reverse _
lemma Zkm {f:Fin n→ ℕ} {x:ℕ}:x∈ Zqr f↔∃ i,f i+1= x:=by
 simp [Zqr,List.mem_ofFn]
lemma Zj3 {f:Fin n→ ℕ} {x:ℕ}:x∈ Zpw f↔∃ i,f i+1= x:=by
 rw [Zpw,List.mem_reverse,Zkm]
lemma Za4 {j i:ℕ} (g:Fin j→ ℕ) (h:Fin i→ ℕ) :
  (Zpw (Fin.append g h)).take i= Zpw h:=by
 show ((Zqr (Fin.append g h)).reverse).take i=(Zqr h).reverse
 rw [Zfx,List.reverse_append,List.take_left' (by simp [Zfg])]
lemma Zcw (P:(Fin n→ ℕ)→ Prop) {_:DecidablePred P} :
  Summable fun f=>if P f then Zlq f else 0 :=
 Zh 1 fun f=>by
  split_ifs
  · rw [Real.norm_eq_abs,abs_of_nonneg (Zcp f),one_mul]
  · simp [Zcp]
lemma Zep (P:Prop) {_:Decidable P} (f:Fin n→ ℕ) :
  0≤ if P then Zlq f else 0:=by
 split_ifs <;> [exact Zcp f; exact le_rfl]
lemma Zas (P:(Fin n→ ℕ)→ Prop) {_:DecidablePred P} :
  ∑' f,(if P f then Zlq f else 0)≤1:=by
 rw [← (Zcy n).tsum_eq]
 refine Summable.tsum_le_tsum (fun f=>?_) (Zcw P) (Zbk n)
 split_ifs <;> [exact le_rfl; exact Zcp f]
lemma Zm0 (j i:ℕ) (Q:List ℕ→ Prop) [DecidablePred Q] :
    ∑' f:Fin (j+ i)→ ℕ,(if Q ((Zpw f).take i) then Zlq f else 0) =
      ∑' h:Fin i→ ℕ,if Q (Zpw h) then Zlq h else 0:=by
  set φ:(Fin i→ ℕ)→ ℝ:=fun h=>if Q (Zpw h) then Zlq h else 0 with hφ
  have hφs:HasSum φ (∑' h,φ h):=(Zcw (fun h=>Q (Zpw h))).hasSum
  have hφ0:∀ h,0≤ φ h:=fun h=>Zep _ h
  have qam:HasSum (fun x:(Fin j→ ℕ)×(Fin i→ ℕ)=>Zlq x.1* φ x.2)
      (1*∑' h,φ h) :=
    Zen (h:=fun g:Fin j→ ℕ=>Zlq g) (g:=φ) (Zcy j) hφs
      (Summable.mul_of_nonneg (f:=fun g:Fin j→ ℕ=>Zlq g) (g:=φ)
        (Zbk j) hφs.summable (fun g=>Zcp g) hφ0)
  rw [one_mul] at qam
  rw [← (Fin.appendEquiv j i).tsum_eq,← qam.tsum_eq]
  congr 1; funext x
  obtain ⟨g,h⟩:=x
  have e:(Fin.appendEquiv j i) (g,h)= Fin.append g h:=rfl
  simp only [φ]
  rw [e,Za4,Zci]
  split_ifs <;> ring
lemma Zlp (n i:ℕ) (hi:i≤ n) (Q:List ℕ→ Prop) [DecidablePred Q] :
  ∑' f:Fin n→ ℕ,(if Q ((Zpw f).take i) then Zlq f else 0) =
      ∑' h:Fin i→ ℕ,if Q (Zpw h) then Zlq h else 0:=by
 obtain ⟨j,rfl⟩:∃ j,n= j+ i:=⟨n- i,by omega⟩
 exact Zm0 j i Q
lemma Zex {S M i:ℕ} (h:2^(S+ M+2* i) < 15^ i) :
  (S:ℝ)≤2* i-((i:ℝ)/16+ M):=by
 have h1:2^(16*(S+ M+2* i)) < 2^(63* i):=by
  calc 2^(16*(S+ M+2* i))=(2^(S+ M+2* i))^16:=by rw [← pow_mul,mul_comm]
      _ < (15^ i)^16:=Nat.pow_lt_pow_left h (by norm_num)
      _=(15^16)^ i:=by rw [← pow_mul,← pow_mul,mul_comm]
      _≤(2^63)^ i:=Nat.pow_le_pow_left (by norm_num) i
      _=2^(63* i):=by rw [← pow_mul,mul_comm]
 have h2:16*(S+ M+2* i) < 63* i:=by
  by_contra hc
  exact absurd h1 (not_lt.mpr (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))
 have h3:((16*(S+ M+2* i):ℕ):ℝ) < ((63* i:ℕ):ℝ):=by exact_mod_cast h2
 push_cast at h3; linarith
lemma Zpb {i M:ℕ} (hi:1≤ i) :
  Gn i (((i:ℝ)/16+ M)/8)≤2* Real.exp (-(M:ℝ)/512):=by
 unfold Gn
 have qiu:(0:ℝ) < i:=by exact_mod_cast hi
 have hM:(0:ℝ)≤ M:=Nat.cast_nonneg M
 have h1:Real.exp (-((((i:ℝ)/16+ M)/8)^2/ i))≤ Real.exp (-(M:ℝ)/512):=by
  apply Real.exp_le_exp.mpr
  have:(M:ℝ)/512≤(((i:ℝ)/16+ M)/8)^2/ i:=by
      rw [le_div_iff₀ qiu]
      nlinarith [sq_nonneg ((i:ℝ)/16- M),mul_nonneg qiu.le hM]
  linarith
 have h2:Real.exp (-(((i:ℝ)/16+ M)/8))≤ Real.exp (-(M:ℝ)/512):=by
  apply Real.exp_le_exp.mpr; linarith
 linarith
lemma Zja (n i M:ℕ) (hi1:1≤ i) (hi:i≤ n) :
   ∑' f:Fin n→ ℕ,(if 2^(((Zpw f).take i).sum+ M+2* i) < 15^ i
      then Zlq f else 0)≤2* Real.exp (-(M:ℝ)/512):=by
  have key:=Zlp n i hi (fun P=>2^(P.sum+ M+2* i) < 15^ i)
  beta_reduce at key
  rw [key]
  refine Real.tsum_le_of_sum_le (fun h=>Zep _ h) fun s=>?_
  calc ∑ h∈ s,(if 2^((Zpw h).sum+ M+2* i) < 15^ i then Zlq h else 0)
      ≤ ∑ h∈ s.filter (fun h=>((Zqr h).sum:ℝ)≤2* i-((i:ℝ)/16+ M)),
          Zlq h:=by
        rw [Finset.sum_filter]
        refine sum_le_sum fun h _=>?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Zex (by rwa [Zjb] at h1)) h2
        · exact Zcp h
        · exact le_rfl
   _≤ Gn i (((i:ℝ)/16+ M)/8):=Zd2 s (by positivity)
   _≤ _:=Zpb hi1
lemma Zj0 (M:ℕ) :
  HasSum (fun a:ℕ=>if M < a+1 then (1/2:ℝ)^(a+1) else 0) ((1/2)^ M):=by
 have h:=Zax.mul_left ((1/2:ℝ)^ M)
 rw [mul_one] at h
 refine (hasSum_nat_add_iff' M).mp ?_
 have e1:∑ a∈ range M,(if M < a+1 then (1/2:ℝ)^(a+1) else 0)=0 :=
  sum_eq_zero fun a ha=>by rw [if_neg]; simp at ha; omega
 rw [e1,sub_zero]
 have e2:(fun a:ℕ=>(1/2:ℝ)^ M*(1/2)^(a+1)) =
      fun a=>(fun a:ℕ=>if M < a+1 then (1/2:ℝ)^(a+1) else 0) (a+ M):=by
  funext a; simp only; rw [if_pos (by omega)]; ring
 rw [e2] at h; exact h
lemma Zlc (n M:ℕ) (c:Fin n) :
   ∑' f:Fin n→ ℕ,(if M < f c+1 then Zlq f else 0)=(1/2)^ M:=by
 classical
 have h:=Zf3 n
   (fun i a=>if i= c then (if M < a+1 then (1/2:ℝ)^(a+1) else 0)
      else (1/2)^(a+1))
   (fun i=>if i= c then (1/2)^ M else 1)
   (by intro i a; split_ifs <;> positivity)
   (by intro i; split_ifs; exact Zj0 M; exact Zax)
 simp only [Finset.prod_ite_eq',Finset.mem_univ,if_true] at h
 rw [← h.tsum_eq]
 congr 1; funext f
 rw [Zb8]
 split_ifs with hf
 · refine Finset.prod_congr rfl fun i _=>?_
   by_cases hi:i= c
   · subst hi; simp [hf]
   · simp [hi]
 · exact (Finset.prod_eq_zero (mem_univ c) (by simp [hf])).symm
lemma Zd8 (M:ℕ):(1/2:ℝ)^ M≤ Real.exp (-(M:ℝ)/512):=by
 rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
 apply Real.exp_le_exp.mpr
 have h2:=Real.log_two_gt_d9
 have:Real.log (1/2) = -Real.log 2:=by rw [one_div,Real.log_inv]
 rw [this]
 have hM:(0:ℝ)≤ M:=Nat.cast_nonneg M
 nlinarith
def Zrx (n M:ℕ) (f:Fin n→ ℕ):Prop :=
 (∀ i,1≤ i→ i≤ n→15^ i≤2^(((Zpw f).take i).sum+ M+2* i)) ∧
    ∀ c,f c+1≤ M
open Classical in
theorem Zo2 (n M : ℕ) :
    ∑' f : Fin n → ℕ, (if ¬ Zrx n M f then Zlq f else 0) ≤
      3* n* Real.exp (-(M:ℝ)/512):=by
  classical
  set B1 : ℕ → (Fin n → ℕ) → ℝ := fun i f =>
    if 2^(((Zpw f).take i).sum+ M+2* i) < 15^ i then Zlq f else 0 with hB1
  set B2 : Fin n → (Fin n → ℕ) → ℝ := fun c f =>
    if M < f c+1 then Zlq f else 0 with hB2
  have qkw:∀ i,Summable (B1 i):=fun i=>Zcw _
  have qk1:∀ c,Summable (B2 c):=fun c=>Zcw _
  have qjb:∀ i f,0≤ B1 i f:=fun i f=>Zep _ f
  have qi7:∀ c f,0≤ B2 c f:=fun c f=>Zep _ f
  have hpt:∀ f,(if ¬ Zrx n M f then Zlq f else 0) ≤
      ∑ i∈ Icc 1 n,B1 i f+∑ c,B2 c f:=by
    intro f
    have h0:0≤∑ i∈ Icc 1 n,B1 i f:=sum_nonneg fun i _=>qjb i f
    have h0':0≤∑ c,B2 c f:=sum_nonneg fun c _=>qi7 c f
    by_cases hE':Zrx n M f
    · rw [if_neg (not_not.mpr hE')]; linarith
    · rw [if_pos hE']
      have hE:=hE'
      unfold Zrx at hE
      rw [not_and_or] at hE
      rcases hE with hE | hE
      · push Not at hE
        obtain ⟨i,hi1,hin,hi⟩:=hE
        have:B1 i f= Zlq f:=by simp only [B1]; rw [if_pos hi]
        have:=single_le_sum (fun i _=>qjb i f) (mem_Icc.mpr ⟨hi1,hin⟩)
        linarith
      · push Not at hE
        obtain ⟨c,hc⟩:=hE
        have:B2 c f= Zlq f:=by simp only [B2]; rw [if_pos hc]
        have:=single_le_sum (fun c _=>qi7 c f) (mem_univ c)
        linarith
  have hs1:Summable fun f=>∑ i∈ Icc 1 n,B1 i f:=summable_sum fun i _=>qkw i
  have hs2:Summable fun f=>∑ c,B2 c f:=summable_sum fun c _=>qk1 c
  calc _ ≤ ∑' f, (∑ i ∈ Icc 1 n, B1 i f + ∑ c, B2 c f) :=
        Summable.tsum_le_tsum hpt (Zcw _) (hs1.add hs2)
    _ = ∑ i ∈ Icc 1 n, ∑' f, B1 i f + ∑ c, ∑' f, B2 c f := by
        rw [Summable.tsum_add hs1 hs2, Summable.tsum_finsetSum fun i _ => qkw i,
          Summable.tsum_finsetSum fun c _=>qk1 c]
    _ ≤ ∑ i ∈ Icc 1 n, 2 * Real.exp (-(M : ℝ) / 512) + ∑ c : Fin n, Real.exp (-(M : ℝ) / 512) := by
        refine add_le_add (sum_le_sum fun i hi=>?_) (sum_le_sum fun c _=>?_)
        · obtain ⟨hi1,hin⟩:=mem_Icc.mp hi
          exact Zja n i M hi1 hin
        · simp only [B2]; rw [Zlc]; exact Zd8 M
    _ = 3 * n * Real.exp (-(M : ℝ) / 512) := by
        simp only [sum_const,Nat.card_Icc,card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [show n+1-1= n by omega]; ring
def Zsb (T M k l:ℕ) (P:List ℕ):Prop :=
 (P.take k).sum≤ T∧ T < P.sum∧ P.sum= l ∧
    (∀ i,1≤ i→ i≤ P.length→15^ i≤2^((P.take i).sum+ M+2* i))∧∀ x∈ P,x≤ M
lemma Zhf {L:List ℕ} {i i':ℕ} (h:i≤ i'):(L.take i).sum≤(L.take i').sum:=by
 have:L.take i=(L.take i').take i:=by rw [List.take_take,min_eq_left h]
 rw [this]
 exact (List.take_sublist _ _).sum_le_sum (fun _ _=>Nat.zero_le _)
lemma Zej (L:List ℕ) (i:ℕ):(L.take i).sum≤ L.sum :=
 (List.take_sublist _ _).sum_le_sum (fun _ _=>Nat.zero_le _)
lemma Zip {T M k l k' l':ℕ} {L:List ℕ} (h:Zsb T M k l (L.take (k+1)))
  (h':Zsb T M k' l' (L.take (k'+1))):k= k'∧ l= l':=by
 obtain ⟨h1,h2,h3, -, -⟩:=h
 obtain ⟨h1',h2',h3', -, -⟩:=h'
 rw [List.take_take,min_eq_left (by omega)] at h1 h1'
 have hk:k= k':=by
  by_contra qs
  rcases Nat.lt_or_gt_of_ne qs with q9 | q9
  · have:=Zhf (L:=L) (show k+1≤ k' by omega); omega
  · have:=Zhf (L:=L) (show k'+1≤ k by omega); omega
 subst hk
 exact ⟨rfl,by omega⟩
lemma Zdf {L:List ℕ} {M:ℕ} (hL:∀ x∈ L,x≤ M) (k:ℕ) :
  (L.take (k+1)).sum≤(L.take k).sum+ M:=by
 rw [List.take_add_one,List.sum_append]
 have:(L[k]?.toList).sum≤ M:=by
  cases h:L[k]? with
  | none=>simp
  | some x=>simpa using hL x (List.mem_of_getElem? h)
 omega
lemma Zco {n i:ℕ} (hi:1≤ i) (h:15^ i≤3^ n*4^ i):25* i < 21* n:=by
 by_contra hc
 push Not at hc
 have h2:(15^21)^ i≤(3^25*4^21)^ i:=by
  calc (15^21)^ i=(15^ i)^21:=by rw [← pow_mul,← pow_mul,mul_comm]
      _≤(3^ n*4^ i)^21:=Nat.pow_le_pow_left h 21
      _=3^(21* n)*4^(21* i):=by rw [mul_pow,← pow_mul,← pow_mul,mul_comm n,mul_comm i]
      _≤3^(25* i)*4^(21* i):=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hc)
      _=(3^25*4^21)^ i:=by rw [mul_pow,← pow_mul,← pow_mul]
 have:=(Nat.pow_le_pow_iff_left (by omega:i≠0)).mp h2
 norm_num at this
lemma Zgz {n M T:ℕ} (hL:T+2* M+1= Nat.log 2 (3^ n)) :
  2^(T+ M)≤3^ n :=
 le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  (Nat.pow_log_le_self 2 (by positivity))
theorem Zh0 {n M T:ℕ} (hn:1≤ n) (hL:T+2* M+1= Nat.log 2 (3^ n))
   {L:List ℕ} (q2:L.length= n)
   (qcq:∀ i,1≤ i→ i≤ n→15^ i≤2^((L.take i).sum+ M+2* i))
   (hel:∀ x∈ L,x≤ M) :
   ∃ k l,k+1≤ n∧25* k < 21* n∧ T < l∧ l≤ T+ M∧ Zsb T M k l (L.take (k+1)):=by
 classical
 have hT:=Zgz hL
 have bound15:∀ i,1≤ i→ i≤ n→(L.take i).sum≤ T→25* i < 21* n:=by
   intro i hi1 hin hs
   apply Zco hi1
   calc 15^ i≤2^((L.take i).sum+ M+2* i):=qcq i hi1 hin
     _≤2^(T+ M+2* i):=Nat.pow_le_pow_right (by norm_num) (by omega)
     _=2^(T+ M)*4^ i:=by rw [pow_add,pow_mul]; norm_num
     _≤3^ n*4^ i:=Nat.mul_le_mul_right _ hT
 have qcs:T < (L.take (n-1+1)).sum:=by
   rw [Nat.sub_add_cancel hn]
   by_contra hc
   push Not at hc
   have:=bound15 n hn le_rfl hc
   omega
 have qo:∃ i,T < (L.take (i+1)).sum:=⟨n-1,qcs⟩
 set k:=Nat.find qo with hk
 have qfl:T < (L.take (k+1)).sum:=Nat.find_spec qo
 have hkn:k≤ n-1:=Nat.find_min' qo qcs
 have hTk:(L.take k).sum≤ T:=by
   rcases Nat.eq_zero_or_pos k with h0 | qd
   · rw [h0]; simp
   · have:=Nat.find_min qo (show k-1 < k by omega)
     rw [Nat.sub_add_cancel qd] at this
     omega
 refine ⟨k,(L.take (k+1)).sum,by omega,?_,qfl,?_,?_⟩
 · rcases Nat.eq_zero_or_pos k with h0 | qd
   · rw [h0]; omega
   · exact bound15 k qd (by omega) hTk
 · have:=Zdf hel k; omega
 · refine ⟨?_,qfl,rfl,?_,?_⟩
   · rw [List.take_take,min_eq_left (by omega)]; exact hTk
   · intro i hi1 hi
     rw [List.length_take] at hi
     rw [List.take_take,min_eq_left (by omega)]
     exact qcq i hi1 (by omega)
   · intro x hx
     exact hel x (List.mem_of_mem_take hx)
lemma Zns {n M:ℕ} {f:Fin n→ ℕ} (hE:Zrx n M f):∀ x∈ Zpw f,x≤ M:=by
 intro x hx
 obtain ⟨c,rfl⟩:=Zj3.mp hx
 exact hE.2 c
end TaoCollatz
end Tao_Sec6Event

section Tao_Sec6Fourier
open Finset ComplexConjugate
namespace TaoCollatz
lemma Zdm (n:ℕ) (l₁ l₂:List ℕ) :
  Zne n (l₁ ++ l₂) =
      3^ l₂.length* Zne n l₁*((2:ZMod (3^ n))^ l₂.sum)⁻¹+ Zne n l₂:=by
 have hu:=(Zls n).pow (l₁ ++ l₂).sum
 rw [← hu.mul_left_inj,Zfe,Zc7,List.sum_append,pow_add]
 have h2:((2:ZMod (3^ n))^ l₂.sum)⁻¹*2^ l₂.sum=1 :=
  ZMod.inv_mul_of_unit _ ((Zls n).pow _)
 push_cast
 rw [← Zfe n l₁,← Zfe n l₂]
 linear_combination (-(3^ l₂.length* Zne n l₁*2^ l₁.sum):ZMod (3^ n))* h2
lemma Zfd {e n:ℕ} (hen:e≤ n) (l:List ℕ) :
  ZMod.castHom (pow_dvd_pow 3 hen) (ZMod (3^ e)) (Zne n l)= Zne e l:=by
 have hu:=(Zls e).pow l.sum
 rw [← hu.mul_left_inj]
 have h1:=congrArg (ZMod.castHom (pow_dvd_pow 3 hen) (ZMod (3^ e))) (Zfe n l)
 rw [map_mul,map_pow,map_ofNat,map_natCast] at h1
 rw [h1,Zfe]
lemma Zph (n:ℕ) (x:ZMod (3^ n)):‖ψ3 n x‖=1:=Circle.norm_coe _
lemma Zj1 (n k:ℕ) :
  ψ3 n (k:ZMod (3^ n))= Complex.exp (2* Real.pi* Complex.I* k/(3^ n:ℂ)):=by
 have:=ZMod.stdAddChar_coe (N:=3^ n) (k:ℤ)
 push_cast at this
 exact this
lemma Zi0 {e n:ℕ} (hen:e≤ n) (y:ZMod (3^ n)) :
  ψ3 n ((3:ZMod (3^ n))^(n- e)* y) =
      ψ3 e (ZMod.castHom (pow_dvd_pow 3 hen) (ZMod (3^ e)) y):=by
 rw [ZMod.castHom_apply,ZMod.cast_eq_val]
 have:(3:ZMod (3^ n))^(n- e)* y=((3^(n- e)* y.val:ℕ):ZMod (3^ n)):=by
  push_cast; rw [ZMod.natCast_zmod_val]
 rw [this,Zj1,Zj1]
 congr 1
 have h3:(3:ℂ)^ n=3^(n- e)*3^ e:=by rw [← pow_add,Nat.sub_add_cancel hen]
 rw [h3]
 push_cast
 field_simp
lemma Zks (e:ℕ) (ζ Z:ZMod (3^ e)) :
  ψ3 e (-(ζ* Z)) =
      Complex.exp (-2* Real.pi* Complex.I*((ζ.val* Z.val:ℕ):ℂ)/(3^ e:ℂ)):=by
 have : -(ζ* Z)=(((-((ζ.val* Z.val:ℕ):ℤ)):ℤ):ZMod (3^ e)):=by
  push_cast; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
 rw [this,ψ3,ZMod.stdAddChar_coe]
 push_cast
 ring_nf
lemma Zh4 (e:ℕ) (ζ:ZMod (3^ e)) :
  Zmn e ζ=∑' f:Fin e→ ℕ,(Zlq f:ℂ)* ψ3 e (-(ζ* Zne e (Zqr f))):=by
 unfold Zmn
 congr 1; funext f
 rw [Zks]
lemma Zg5 {N:ℕ} (F:(Fin N→ ℕ)→ ℂ) (hF:∀ f,‖F f‖≤1) (f:Fin N→ ℕ) :
  ‖(Zlq f:ℂ)* F f‖≤ Zlq f:=by
 rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Zcp f)]
 exact mul_le_of_le_one_right (Zcp f) (hF f)
lemma Zbi {N:ℕ} (F:(Fin N→ ℕ)→ ℂ) (hF:∀ f,‖F f‖≤1) :
  Summable fun f=>‖(Zlq f:ℂ)* F f‖ :=
 Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (Zg5 F hF) (Zbk N)
lemma Zr {N:ℕ} (P:(Fin N→ ℕ)→ Prop) [DecidablePred P]
  (F:(Fin N→ ℕ)→ ℂ) (hF:∀ f,‖F f‖≤1) :
  Summable fun f=>‖if P f then (Zlq f:ℂ)* F f else 0‖:=by
 refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun f=>?_) (Zbk N)
 split_ifs
 · exact Zg5 F hF f
 · simp [Zcp]
lemma Zft (N:ℕ):∑' f:Fin N→ ℕ,(Zlq f:ℂ)=1:=by
 rw [← Complex.ofReal_tsum,(Zcy N).tsum_eq,Complex.ofReal_one]
lemma Zqp (d e:ℕ) (ζ:ZMod (3^ e)) :
  ∑' g:Fin (d+ e)→ ℕ,(Zlq g:ℂ)* ψ3 e (-(ζ* Zne e (Zqr g))) =
      Zmn e ζ:=by
 rw [Zh4]
 set F:(Fin e→ ℕ)→ ℂ:=fun h=>(Zlq h:ℂ)* ψ3 e (-(ζ* Zne e (Zqr h)))
 have hF:Summable fun h=>‖F h‖ :=
  Zbi (fun h=>ψ3 e (-(ζ* Zne e (Zqr h)))) (fun _=>(Zph _ _).le)
 have hW:Summable fun g:Fin d→ ℕ=>‖(Zlq g:ℂ)‖:=by
  have:=Zbi (N:=d) (fun _=>1) (fun _=>by simp)
  simpa using this
 have qam:=tsum_mul_tsum_of_summable_norm hW hF
 rw [Zft,one_mul] at qam
 rw [qam,← (Fin.appendEquiv d e).tsum_eq]
 congr 1; funext x
 obtain ⟨g,h⟩:=x
 have e1:(Fin.appendEquiv d e) (g,h)= Fin.append g h:=rfl
 have e2:Zne e (Zqr g ++ Zqr h)= Zne e (Zqr h):=by
  have:=Zal (Zqr g) (Zqr h) (Zfg h) e le_rfl
  rwa [ZMod.castHom_apply,ZMod.cast_id] at this
 simp only [F]
 rw [e1,Zfx,e2,Zci]
 push_cast; ring
lemma Ze {e:ℕ} (he:1≤ e) {z:ZMod (3^ e)} (hz:IsUnit z) :
  ¬ 3∣ z.val:=by
 intro h3
 have hc:=(ZMod.isUnit_iff_coprime z.val (3^ e)).mp (by rwa [ZMod.natCast_zmod_val])
 have:Nat.Coprime 3 (3^ e):=Nat.Coprime.coprime_dvd_left h3 hc
 rw [Nat.coprime_pow_right_iff (by omega)] at this
 norm_num at this
lemma Zg {e v:ℕ} (hv:¬ 3∣ v):IsUnit (v:ZMod (3^ e)):=by
 rw [ZMod.isUnit_iff_coprime]
 exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hv).symm.pow_right e
lemma Zbt (n l:ℕ):IsUnit ((2:ZMod (3^ n))^ l)⁻¹ :=
 IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ ((Zls n).pow l))
def Zs5 (C A':ℝ):Prop :=
 ∀ e:ℕ,1≤ e→∀ ζ:ZMod (3^ e),¬ (3∣ ζ.val)→‖Zmn e ζ‖≤ C*(e:ℝ)^(-A')
lemma Zgk {C A':ℝ} (H:Zs5 C A') {j₀ j n' K l:ℕ} (hj:j₀= j+ n')
    (hn':1≤ n') (v:ℕ) (hv:¬ 3∣ v) (ξ:ZMod (3^(j₀+ K)))
    (hξ:ξ=3^ j*(v:ZMod (3^(j₀+ K)))) :
    ‖∑' g:Fin j₀→ ℕ,(Zlq g:ℂ)* ψ3 (j₀+ K)
      (-(ξ*(3^ K* Zne (j₀+ K) (Zqr g)*((2:ZMod (3^(j₀+ K)))^ l)⁻¹)))‖ ≤
      C*(n':ℝ)^(-A'):=by
  subst hj hξ
  have qh:n'≤ j+ n'+ K:=by omega
  set π:=ZMod.castHom (pow_dvd_pow 3 qh) (ZMod (3^ n'))
  set u:ZMod (3^(j+ n'+ K)):=((2:ZMod (3^(j+ n'+ K)))^ l)⁻¹
  set ζ:ZMod (3^ n'):=(v:ZMod (3^ n'))* π u with hζ
  have hpt:∀ g:Fin (j+ n')→ ℕ,
      ψ3 (j+ n'+ K) (-((3:ZMod (3^(j+ n'+ K)))^ j*(v:ZMod (3^(j+ n'+ K))) *
        (3^ K* Zne (j+ n'+ K) (Zqr g)* u))) =
      ψ3 n' (-(ζ* Zne n' (Zqr g))):=by
    intro g
    have e1 : -((3:ZMod (3^(j+ n'+ K)))^ j*(v:ZMod (3^(j+ n'+ K))) *
        (3^ K* Zne (j+ n'+ K) (Zqr g)* u)) =
        (3:ZMod (3^(j+ n'+ K)))^(j+ n'+ K- n') *
          (-((v:ZMod (3^(j+ n'+ K)))* u* Zne (j+ n'+ K) (Zqr g))):=by
      rw [show j+ n'+ K- n'= j+ K by omega,pow_add (3:ZMod (3^(j+ n'+ K))) j K]; ring
    rw [e1,Zi0 qh]
    congr 1
    rw [map_neg,map_mul,map_mul,map_natCast,Zfd qh,hζ,mul_assoc]
  simp_rw [hpt]
  rw [Zqp j n' ζ]
  refine H n' hn' ζ (Ze hn' ?_)
  exact (Zg hv).mul ((Zbt _ l).map π)
lemma Zlm {N n:ℕ} (P:(Fin N→ ℕ)→ Prop) [DecidablePred P]
    (V:(Fin N→ ℕ)→ ZMod (3^ n)) (ξ:ZMod (3^ n)) :
    Zs1 (fun Y=>((∑' f,if P f∧ V f= Y then Zlq f else 0:ℝ):ℂ)) ξ =
      ∑' f,if P f then (Zlq f:ℂ)* ψ3 n (-(ξ* V f)) else 0:=by
  classical
  unfold Zs1
  simp_rw [Complex.ofReal_tsum,← tsum_mul_right]
  rw [← Summable.tsum_finsetSum]
  · congr 1; funext f
    by_cases hP:P f
    · simp only [hP,true_and,if_true]
      rw [Finset.sum_eq_single (V f)]
      · simp
      · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
      · intro h; exact absurd (mem_univ _) h
    · simp [hP]
  · intro Y _
    refine Summable.of_norm_bounded (Zbk N) fun f=>?_
    rw [norm_mul,Zph,mul_one]
    split_ifs
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Zcp f)]
    · simp [Zcp]
lemma Zcx (P:List ℕ) :
   Znz P.reverse=∑ j∈ range P.length,3^ j*2^(P.sum-(P.take (j+1)).sum):=by
 induction P with
 | nil=>simp [Znz]
 | cons x P ih =>
   rw [List.reverse_cons,Zc7,ih]
   have h1:Znz [x]=1:=by simp [Znz]
   have h2:[x].length=1:=rfl
   have hl:(x :: P).length= P.length+1:=rfl
   rw [h1,h2,List.sum_reverse,hl,Finset.sum_range_succ']
   simp only [List.sum_cons,List.take_succ_cons,List.take_zero,List.sum_nil,add_zero,
      Nat.add_sub_add_left,Nat.add_sub_cancel_left,pow_zero,one_mul,mul_one,pow_one]
   rw [Finset.mul_sum]
   congr 1
   refine Finset.sum_congr rfl fun j _=>?_
   rw [pow_succ]; ring
lemma Zar (P:List ℕ) (M:ℕ)
    (hP:∀ i,1≤ i→ i≤ P.length→15^ i≤2^((P.take i).sum+ M+2* i)) :
    (Znz P.reverse:ℝ)≤4/3*2^(P.sum+ M):=by
  rw [Zcx]
  push_cast
  have qj : ∀ j ∈ range P.length, (3 : ℝ) ^ j * 2 ^ (P.sum - (P.take (j + 1)).sum) ≤
      2^(P.sum+ M)*(4/15*(4/5)^ j):=by
    intro j hj
    have qp:=mem_range.mp hj
    have hc:=hP (j+1) (by omega) (by omega)
    have hc':(15:ℝ)^(j+1)≤2^((P.take (j+1)).sum+ M+2*(j+1)):=by
      exact_mod_cast hc
    set σ:=(P.take (j+1)).sum
    have hσ:σ≤ P.sum:=Zej P (j+1)
    have h2:(2:ℝ)^(P.sum- σ)*2^ σ=2^ P.sum:=by rw [← pow_add,Nat.sub_add_cancel hσ]
    have qd:(0:ℝ) < 2^ σ:=by positivity
    have qo8:(15:ℝ)^(j+1)≤2^ σ*2^ M*(2^2)^(j+1):=by
      rw [← pow_add,← pow_mul,← pow_add]; exact hc'
    have key : (3 : ℝ) ^ j * 2 ^ (P.sum - σ) * (15 ^ (j + 1)) ≤
        (3:ℝ)^ j*2^(P.sum- σ)*(2^ σ*2^ M*(2^2)^(j+1)) :=
      mul_le_mul_of_nonneg_left qo8 (by positivity)
    have e1 : (3 : ℝ) ^ j * 2 ^ (P.sum - σ) * (2 ^ σ * 2 ^ M * (2 ^ 2) ^ (j + 1)) =
        2^(P.sum+ M)*(4/15*(4/5)^ j)*15^(j+1):=by
      rw [pow_add (2:ℝ) P.sum M,← h2]
      have:(15:ℝ)^(j+1)=15*(3^ j*5^ j):=by rw [pow_succ,← mul_pow]; norm_num; ring
      rw [this,div_pow]
      field_simp
      ring
    rw [e1] at key
    exact le_of_mul_le_mul_right key (by positivity)
  calc ∑ j ∈ range P.length, (3 : ℝ) ^ j * 2 ^ (P.sum - (P.take (j + 1)).sum)
      ≤ ∑ j∈ range P.length,2^(P.sum+ M)*(4/15*(4/5:ℝ)^ j):=sum_le_sum qj
    _ = 2 ^ (P.sum + M) * (4 / 15) * ∑ j ∈ range P.length, (4 / 5 : ℝ) ^ j := by
        rw [Finset.mul_sum]; congr 1; funext j; ring
    _ ≤ 2 ^ (P.sum + M) * (4 / 15) * 5 := by
        gcongr
        have:=(summable_geometric_of_lt_one (by norm_num:(0:ℝ)≤4/5)
          (by norm_num)).sum_le_tsum (range P.length) (fun j _=>by positivity)
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
        norm_num at this ⊢; linarith
    _=4/3*2^(P.sum+ M):=by ring
theorem Zsc {n T M k l K:ℕ} (hlM:2^(l+ M+1)≤3^ n) {h h':Fin K→ ℕ}
  (hG:Zsb T M k l (Zpw h)) (hG':Zsb T M k l (Zpw h'))
  (hX:Zne n (Zqr h)= Zne n (Zqr h')):h= h':=by
 have qg:(Zqr h).sum= l:=by rw [← Zjb]; exact hG.2.2.1
 have qhm:(Zqr h').sum= l:=by rw [← Zjb]; exact hG'.2.2.1
 have q9:∀ g:Fin K→ ℕ,Zsb T M k l (Zpw g)→ Znz (Zqr g) < 3^ n:=by
  intro g hg
  have hb:=Zar (Zpw g) M hg.2.2.2.1
  rw [Zpw,List.reverse_reverse] at hb
  rw [← Zpw,hg.2.2.1] at hb
  have h3:((2:ℝ)^(l+ M+1))≤(3:ℝ)^ n:=by exact_mod_cast hlM
  have:(Znz (Zqr g):ℝ) < 3^ n:=by
   rw [pow_succ] at h3
   have:(0:ℝ) < 2^(l+ M):=by positivity
   linarith
  exact_mod_cast this
 have qhc:Znz (Zqr h) ≡ Znz (Zqr h') [MOD 3^ n]:=by
  rw [← ZMod.natCast_eq_natCast_iff,← Zfe,← Zfe,hX,qg,qhm]
 exact Zch (Zbj (by rw [Zfg,Zfg])
  (Zke h) (Zke h') (by rw [qg,qhm]) (q9 h hG) (q9 h' hG') qhc)
open scoped Classical in
noncomputable def Zta (n T M k l K:ℕ) (Y:ZMod (3^ n)):ℝ :=
 ∑' h:Fin K→ ℕ,if Zsb T M k l (Zpw h)∧ Zne n (Zqr h)= Y
  then Zlq h else 0
lemma Zkb (n T M k l K:ℕ) (Y:ZMod (3^ n)):0≤ Zta n T M k l K Y :=
 tsum_nonneg fun h=>Zep _ h
lemma Zp6 {n T M k l K:ℕ} (hlM:2^(l+ M+1)≤3^ n) (Y:ZMod (3^ n)) :
    Zta n T M k l K Y≤(1/2)^ l:=by
  classical
  unfold Zta
  by_cases qo:∃ h:Fin K→ ℕ,Zsb T M k l (Zpw h)∧ Zne n (Zqr h)= Y
  · obtain ⟨h₀,hG₀,hX₀⟩:=qo
    rw [tsum_eq_single h₀]
    · rw [if_pos ⟨hG₀,hX₀⟩,Zlq,← Zjb,hG₀.2.2.1]
    · intro h qs
      rw [if_neg]
      rintro ⟨hG,hX⟩
      exact qs (Zsc hlM hG hG₀ (hX.trans hX₀.symm))
  · push Not at qo
    have:∀ h:Fin K→ ℕ,(if Zsb T M k l (Zpw h)∧ Zne n (Zqr h)= Y
       then Zlq h else 0)=0:=fun h=>if_neg (fun hh=>qo h hh.1 hh.2)
    simp_rw [this,tsum_zero]
    positivity
lemma Zd6 (n T M k l K:ℕ):∑ Y,Zta n T M k l K Y≤1:=by
  classical
  unfold Zta
  rw [← Summable.tsum_finsetSum fun Y _=>Zcw _]
  calc ∑' h:Fin K→ ℕ,∑ Y:ZMod (3^ n),
        (if Zsb T M k l (Zpw h)∧ Zne n (Zqr h)= Y then Zlq h else 0)
      = ∑' h:Fin K→ ℕ,(if Zsb T M k l (Zpw h) then Zlq h else 0):=by
        congr 1; funext h
        by_cases hG:Zsb T M k l (Zpw h)
        · simp only [hG,true_and,if_true]
          rw [Finset.sum_ite_eq]; simp
        · simp [hG]
   _≤1:=Zas _
theorem Zb3 {n T M k l K:ℕ} (hlM:2^(l+ M+1)≤3^ n) :
  ∑ ξ,‖Zs1 (fun Y=>((Zta n T M k l K Y:ℝ):ℂ)) ξ‖^2≤3^ n*(1/2)^ l:=by
 rw [Zk6]
 gcongr
 simp_rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
 calc ∑ Y,Zta n T M k l K Y^2≤∑ Y,(1/2:ℝ)^ l* Zta n T M k l K Y:=by
        refine sum_le_sum fun Y _=>?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (Zp6 hlM Y) (Zkb _ _ _ _ _ _ Y)
  _=(1/2)^ l*∑ Y,Zta n T M k l K Y:=by rw [Finset.mul_sum]
  _≤(1/2)^ l*1:=by gcongr; exact Zd6 _ _ _ _ _ _
  _=(1/2)^ l:=mul_one _
theorem Znx {j₀ K l:ℕ} (G:List ℕ→ Prop) [DecidablePred G]
   (hG:∀ P,G P→ P.sum= l) (ξ:ZMod (3^(j₀+ K))) :
   ∑' f:Fin (j₀+ K)→ ℕ,(if G ((Zpw f).take K) then
        (Zlq f:ℂ)* ψ3 (j₀+ K) (-(ξ* Zne (j₀+ K) (Zqr f))) else 0) =
    (∑' g:Fin j₀→ ℕ,(Zlq g:ℂ)* ψ3 (j₀+ K)
        (-(ξ*(3^ K* Zne (j₀+ K) (Zqr g)*((2:ZMod (3^(j₀+ K)))^ l)⁻¹)))) *
    ∑' h:Fin K→ ℕ,(if G (Zpw h) then
        (Zlq h:ℂ)* ψ3 (j₀+ K) (-(ξ* Zne (j₀+ K) (Zqr h))) else 0):=by
 rw [tsum_mul_tsum_of_summable_norm
   (Zbi _ (fun _=>(Zph _ _).le))
   (Zr _ _ (fun _=>(Zph _ _).le)),
   ← (Fin.appendEquiv j₀ K).tsum_eq]
 congr 1; funext x
 obtain ⟨g,h⟩:=x
 have e1:(Fin.appendEquiv j₀ K) (g,h)= Fin.append g h:=rfl
 rw [e1,Za4]
 split_ifs with hGh
 · have hs:(Zqr h).sum= l:=by rw [← Zjb]; exact hG _ hGh
   rw [Zfx,Zdm,Zfg,hs,Zci]
   have : -(ξ*(3^ K* Zne (j₀+ K) (Zqr g)*((2:ZMod (3^(j₀+ K)))^ l)⁻¹ +
        Zne (j₀+ K) (Zqr h))) =
        -(ξ*(3^ K* Zne (j₀+ K) (Zqr g)*((2:ZMod (3^(j₀+ K)))^ l)⁻¹)) +
        -(ξ* Zne (j₀+ K) (Zqr h)):=by ring
   rw [this,AddChar.map_add_eq_mul]
   push_cast; ring
 · simp
open scoped Classical in
noncomputable def gkl (n T M k l:ℕ) (Y:ZMod (3^ n)):ℝ :=
 ∑' f:Fin n→ ℕ,if Zsb T M k l ((Zpw f).take (k+1))∧ Zne n (Zqr f)= Y
  then Zlq f else 0
lemma Zjg {n m:ℕ} (q:ZMod (3^ n)→ ℝ) (Y:ZMod (3^ n)) :
  Ztb m (fun Y=>(q Y:ℂ)) Y=((Zsv m q Y:ℝ):ℂ):=by
 unfold Ztb Zsv
 push_cast
 rfl
lemma Zhq {n m:ℕ} (q:ZMod (3^ n)→ ℝ) :
  Zs4 m q=∑ Y,‖(q Y:ℂ)- Ztb m (fun Y=>(q Y:ℂ)) Y‖:=by
 unfold Zs4
 refine sum_congr rfl fun Y _=>?_
 rw [Zjg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
lemma Zkz {n m:ℕ} (ql:m≤ n) (ξ:ZMod (3^ n)) (hξ:(3:ZMod (3^ n))^ m* ξ≠0) :
  ∃ j v:ℕ,¬ 3∣ v∧ j+ m < n∧ ξ=3^ j*(v:ZMod (3^ n)):=by
 have hξ0:ξ.val≠0:=by
  intro h0; rw [ZMod.val_eq_zero] at h0; rw [h0,mul_zero] at hξ; exact hξ rfl
 obtain ⟨j,v,hv,hjv⟩:=Nat.exists_eq_pow_mul_and_not_dvd hξ0 3 (by norm_num)
 have hξe:ξ=3^ j*(v:ZMod (3^ n)):=by
  rw [← ZMod.natCast_zmod_val ξ,hjv]; push_cast; ring
 refine ⟨j,v,hv,?_,hξe⟩
 by_contra hc
 push Not at hc
 apply hξ
 rw [hξe,← mul_assoc,← pow_add]
 have:(3:ZMod (3^ n))^(m+ j)=0:=by
  rw [show m+ j= n+(m+ j- n) by omega,pow_add]
  rw [show (3:ZMod (3^ n))^ n=0 by exact_mod_cast ZMod.natCast_self (3^ n),zero_mul]
 rw [this,zero_mul]
theorem Zme {C₁ A' : ℝ} (hA' : 0 ≤ A') (H : Zs5 C₁ A') {n m k l T M : ℕ}
   (hn:100≤ n) (hkn:k+1≤ n) (hk:25* k < 21* n) (ql:m≤ n) (qcn:9* n≤10* m)
   (hl:l≤ T+ M) (hTl:T < l) (hL:T+2* M+1= Nat.log 2 (3^ n)) :
   Zs4 m (gkl n T M k l) ≤ |C₁| * ((n:ℝ)/20)^(-A')*2^(M+1):=by
 classical
 have h3n:3^ n < 2^(T+2* M+1+1):=by
   rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) _
 have hlM : 2 ^ (l + M + 1) ≤ 3 ^ n :=
   (Nat.pow_le_pow_right (by norm_num) (show l+ M+1≤ Nat.log 2 (3^ n) by omega)).trans
     (Nat.pow_log_le_self 2 (by positivity))
 set B:ℝ := |C₁| * ((n:ℝ)/20)^(-A') with hB
 have qx:0≤ B:=mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
 obtain ⟨j₀,rfl⟩:∃ j₀,n= j₀+(k+1):=⟨n-(k+1),by omega⟩
 set N:=j₀+(k+1) with hN
 set G:List ℕ→ Prop:=Zsb T M k l with hGdef
 have hGs:∀ P,G P→ P.sum= l:=fun P hP=>hP.2.2.1
 set a:ZMod (3^ N)→ ℝ:=Zta N T M k l (k+1) with ha
 have qow:∀ ξ,Zs1 (fun Y=>((gkl N T M k l Y:ℝ):ℂ)) ξ =
     (∑' g : Fin j₀ → ℕ, (Zlq g : ℂ) * ψ3 N
        (-(ξ*(3^(k+1)* Zne N (Zqr g)*((2:ZMod (3^ N))^ l)⁻¹)))) *
     Zs1 (fun Y=>((a Y:ℝ):ℂ)) ξ:=by
   intro ξ
   have e1:=Zlm (fun f:Fin N→ ℕ=>G ((Zpw f).take (k+1)))
     (fun f=>Zne N (Zqr f)) ξ
   have e2:=Zlm (fun h:Fin (k+1)→ ℕ=>G (Zpw h))
     (fun h=>Zne N (Zqr h)) ξ
   rw [show (fun Y=>((gkl N T M k l Y:ℝ):ℂ))=(fun Y=>((∑' f:Fin N→ ℕ,
     if G ((Zpw f).take (k + 1)) ∧ Zne N (Zqr f) = Y then Zlq f else 0 : ℝ)
        : ℂ)) from rfl,e1,Znx G hGs ξ]
   congr 1
   rw [show (fun Y => ((a Y : ℝ) : ℂ)) = (fun Y => ((∑' h : Fin (k + 1) → ℕ,
     if G (Zpw h)∧ Zne N (Zqr h)= Y then Zlq h else 0:ℝ):ℂ)) from rfl,
     e2]
 have hS : ∀ ξ : ZMod (3 ^ N), (3 : ZMod (3 ^ N)) ^ m * ξ ≠ 0 →
     ‖∑' g : Fin j₀ → ℕ, (Zlq g : ℂ) * ψ3 N
        (-(ξ*(3^(k+1)* Zne N (Zqr g)*((2:ZMod (3^ N))^ l)⁻¹)))‖≤ B:=by
   intro ξ hξ
   obtain ⟨j,v,hv,hjm,hξe⟩:=Zkz ql ξ hξ
   have hj:j₀= j+(j₀- j):=by omega
   have qpq:1≤ j₀- j:=by omega
   have qls:20*(j₀- j)≥ N:=by omega
   have:=Zgk H hj qpq v hv ξ hξe (l:=l)
   refine this.trans ?_
   have qd:(0:ℝ) < (N:ℝ)/20:=by
     have:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
     positivity
   have qh:(N:ℝ)/20≤((j₀- j:ℕ):ℝ):=by
     have:((N:ℕ):ℝ)≤((20*(j₀- j):ℕ):ℝ):=by exact_mod_cast qls
     push_cast at this ⊢
     rw [Nat.cast_sub (by omega)] at this ⊢
     linarith
   have:=Real.rpow_le_rpow_of_nonpos qd qh (by linarith : -A'≤0)
   calc C₁ * ((j₀ - j : ℕ) : ℝ) ^ (-A') ≤ |C₁| * ((j₀ - j : ℕ) : ℝ) ^ (-A') :=
         mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
     _≤ B:=mul_le_mul_of_nonneg_left this (abs_nonneg _)
 have h3l : (3 : ℝ) ^ N * (1 / 2) ^ l ≤ (2 ^ (M + 1)) ^ 2 := by
   have h1:3^ N≤2^ l*2^(2* M+2):=by
     rw [← pow_add]; exact h3n.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
   have h1':(3:ℝ)^ N≤2^ l*2^(2* M+2):=by exact_mod_cast h1
   have e:(2:ℝ)^ l*(1/2)^ l=1:=by rw [← mul_pow]; norm_num
   calc (3 : ℝ) ^ N * (1 / 2) ^ l ≤ 2 ^ l * 2 ^ (2 * M + 2) * (1 / 2) ^ l :=
         mul_le_mul_of_nonneg_right h1' (by positivity)
     _=(2^(M+1))^2:=by rw [mul_comm (2^ l:ℝ),mul_assoc,e,mul_one,← pow_mul]; ring_nf
 rw [Zhq]
 refine (Ze8 ql _).trans ?_
 have qg : ∑ ξ ∈ (univ : Finset (ZMod (3 ^ N))).filter
     (fun ξ=>(3:ZMod (3^ N))^ m* ξ≠0),
     ‖Zs1 (fun Y=>((gkl N T M k l Y:ℝ):ℂ)) ξ‖^2≤(B*2^(M+1))^2:=by
   calc _ ≤ ∑ ξ ∈ (univ : Finset (ZMod (3 ^ N))).filter
         (fun ξ=>(3:ZMod (3^ N))^ m* ξ≠0),
         B^2*‖Zs1 (fun Y=>((a Y:ℝ):ℂ)) ξ‖^2:=by
         refine sum_le_sum fun ξ hξ=>?_
         rw [qow,norm_mul,mul_pow]
         gcongr
         exact hS ξ (mem_filter.mp hξ).2
     _ ≤ ∑ ξ, B ^ 2 * ‖Zs1 (fun Y => ((a Y : ℝ) : ℂ)) ξ‖ ^ 2 :=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
     _= B^2*∑ ξ,‖Zs1 (fun Y=>((a Y:ℝ):ℂ)) ξ‖^2:=by rw [Finset.mul_sum]
     _≤ B^2*(3^ N*(1/2)^ l):=by gcongr; exact Zb3 hlM
     _≤ B^2*(2^(M+1))^2:=by gcongr
     _=(B*2^(M+1))^2:=by ring
 calc Real.sqrt _≤ Real.sqrt ((B*2^(M+1))^2):=Real.sqrt_le_sqrt qg
   _= B*2^(M+1):=Real.sqrt_sq (by positivity)
end TaoCollatz
end Tao_Sec6Fourier

section Tao_Sec6
open Finset Filter Topology
namespace TaoCollatz
lemma Zo6 {n m:ℕ} (q r:ZMod (3^ n)→ ℝ) (Y:ZMod (3^ n)) :
  Zsv m (fun Y=>q Y+ r Y) Y= Zsv m q Y+ Zsv m r Y:=by
 unfold Zsv; rw [sum_add_distrib,mul_add]
lemma Zkl {n m:ℕ} (q r:ZMod (3^ n)→ ℝ) :
  Zs4 m (fun Y=>q Y+ r Y)≤ Zs4 m q+ Zs4 m r:=by
 unfold Zs4
 rw [← sum_add_distrib]
 refine sum_le_sum fun Y _=>?_
 rw [Zo6]
 calc |q Y+ r Y-(Zsv m q Y+ Zsv m r Y)| = |(q Y- Zsv m q Y)+(r Y- Zsv m r Y)| := by
       ring_nf
  _≤ _:=abs_add_le _ _
lemma Zn8 {n m:ℕ}:Zs4 m (fun _:ZMod (3^ n)=>(0:ℝ))=0:=by
 unfold Zs4 Zsv; simp
lemma Zj6 {n m:ℕ} {ι:Type*} [DecidableEq ι] (s:Finset ι)
   (q:ι→ ZMod (3^ n)→ ℝ) :
   Zs4 m (fun Y=>∑ i∈ s,q i Y)≤∑ i∈ s,Zs4 m (q i):=by
 induction s using Finset.induction_on with
 | empty=>simp only [sum_empty]; rw [Zn8]
 | insert a s ha ih =>
   simp only [sum_insert ha]
   exact (Zkl (q a) (fun Y=>∑ i∈ s,q i Y)).trans (add_le_add le_rfl ih)
def Zsq (n T M:ℕ):Finset (ℕ× ℕ) :=
 ((range n).filter (fun k=>25* k < 21* n)) ×ˢ Ioc T (T+ M)
lemma Zh6 (n T M:ℕ):(Zsq n T M).card≤ n* M:=by
 unfold Zsq
 rw [card_product,Nat.card_Ioc,show T+ M- T= M by omega]
 exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_range n).le)
open scoped Classical in
noncomputable def Zs9 (n T M:ℕ) (Y:ZMod (3^ n)):ℝ :=
 ∑' f:Fin n→ ℕ,if (¬ ∃ p∈ Zsq n T M,Zsb T M p.1 p.2 ((Zpw f).take (p.1+1))) ∧
  Zne n (Zqr f)= Y then Zlq f else 0
lemma Zj5 (n T M:ℕ) (Y:ZMod (3^ n)):0≤ Zs9 n T M Y :=
 tsum_nonneg fun f=>Zep _ f
theorem Ziz (n T M:ℕ) :
    Znm n= fun Y=>∑ p∈ Zsq n T M,gkl n T M p.1 p.2 Y+ Zs9 n T M Y:=by
  classical
  funext Y
  unfold Znm gkl Zs9
  rw [← Summable.tsum_finsetSum fun p _=>Zcw _,
    ← Summable.tsum_add (summable_sum fun p _=>Zcw _) (Zcw _)]
  congr 1; funext f
  by_cases hX:Zne n (Zqr f)= Y
  · by_cases qo:∃ p∈ Zsq n T M,Zsb T M p.1 p.2 ((Zpw f).take (p.1+1))
    · obtain ⟨p₀,hp₀,hG₀⟩:=qo
      rw [if_pos hX,sum_eq_single p₀]
      · rw [if_pos ⟨hG₀,hX⟩,if_neg (fun h=>h.1 ⟨p₀,hp₀,hG₀⟩),add_zero]
      · intro p _ qs
        rw [if_neg]
        rintro ⟨hG, -⟩
        obtain ⟨h1,h2⟩:=Zip hG hG₀
        exact qs (Prod.ext h1 h2)
      · intro h; exact absurd hp₀ h
    · rw [if_pos hX,sum_eq_zero,if_pos ⟨qo,hX⟩,zero_add]
      intro p hp
      rw [if_neg]
      rintro ⟨hG, -⟩
      exact qo ⟨p,hp,hG⟩
  · rw [if_neg hX,sum_eq_zero,if_neg (fun h=>hX h.2),add_zero]
    intro p _
    rw [if_neg (fun h=>hX h.2)]
theorem Zjv {n T M:ℕ} (hn:1≤ n) (hL:T+2* M+1= Nat.log 2 (3^ n)) :
   ∑ Y,Zs9 n T M Y≤3* n* Real.exp (-(M:ℝ)/512):=by
 classical
 unfold Zs9
 rw [← Summable.tsum_finsetSum fun Y _=>Zcw _]
 refine le_trans ?_ (Zo2 n M)
 refine Summable.tsum_le_tsum (fun f=>?_) (summable_sum fun Y _=>Zcw _)
   (Zcw _)
 by_cases qo:∃ p∈ Zsq n T M,Zsb T M p.1 p.2 ((Zpw f).take (p.1+1))
 · rw [sum_eq_zero fun Y _=>if_neg (fun h=>h.1 qo)]
   exact Zep _ f
 · have hE:¬ Zrx n M f:=by
    intro hE
    obtain ⟨k,l,hk1,hk,hTl,hl,hG⟩ :=
        Zh0 hn hL (Zfm f) hE.1 (Zns hE)
    refine qo ⟨(k,l),?_,hG⟩
    simp only [Zsq,mem_product,mem_filter,mem_range,mem_Ioc]
    exact ⟨⟨by omega,hk⟩,hTl,hl⟩
   rw [if_pos hE,sum_eq_single (Zne n (Zqr f))]
   · rw [if_pos ⟨qo,rfl⟩]
   · intro Y _ hY; rw [if_neg (fun h=>hY h.2.symm)]
   · intro h; exact absurd (mem_univ _) h
lemma Zbo {c:ℝ} (hc:0 < c) :
  ∃ N₀:ℕ,∀ n≥ N₀,100≤ n∧2*⌈c* Real.log n⌉₊+1≤ n:=by
 have qm:∀ᶠ x:ℝ in atTop,Real.log x≤(1/(4* c))* x:=by
  have:=Real.isLittleO_log_id_atTop.bound (by positivity:(0:ℝ) < 1/(4* c))
  filter_upwards [this,eventually_ge_atTop 1] with x hx hx1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by simp; linarith)] at hx
  simpa using hx
 have ql6:∀ᶠ n:ℕ in atTop,Real.log n≤(1/(4* c))* n :=
  tendsto_natCast_atTop_atTop.eventually qm
 obtain ⟨N₁,hN₁⟩:=eventually_atTop.mp (ql6.and (eventually_ge_atTop 100))
 refine ⟨N₁,fun n hn=>⟨(hN₁ n hn).2,?_⟩⟩
 obtain ⟨h1,h2⟩:=hN₁ n hn
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast (by omega:1≤ n)
 have qjx:(100:ℝ)≤ n:=by exact_mod_cast h2
 have hl0:0≤ c* Real.log n:=mul_nonneg hc.le (Real.log_nonneg hn1)
 have qhr:=Nat.ceil_lt_add_one hl0
 have hcl:c* Real.log n≤ n/4:=by
  have:=mul_le_mul_of_nonneg_left h1 hc.le
  rw [show c*(1/(4* c)*(n:ℝ))= n/4 by field_simp] at this
  exact this
 have:((2*⌈c* Real.log n⌉₊+1:ℕ):ℝ)≤ n:=by
  push_cast; linarith
 exact_mod_cast this
set_option maxHeartbeats 2000000 in
theorem Zm (h:Zp0):Zhc:=by
 rw [Zcj]
 intro A hA
 set c:ℝ:=512*(A+3) with hc
 have qev:0 < c:=by positivity
 set β:ℝ:=c* Real.log 2 with hβ
 have hβ0:0≤ β:=mul_nonneg qev.le (Real.log_nonneg (by norm_num))
 set A':ℝ:=A+2+ β with hA'
 have qk7:0 < A':=by positivity
 obtain ⟨C₁,hC₁⟩:=h A' qk7
 have H:Zs5 C₁ A':=fun e he ζ hζ=>hC₁ e he ζ hζ
 obtain ⟨N₀,hN₀⟩:=Zbo qev
 refine ⟨4 * |C₁| * 20^ A'+6+2*(N₀:ℝ)^ A,fun m n hm1 ql qcn=>?_⟩
 have qbr:(0:ℝ) < m:=by exact_mod_cast hm1
 have hrm:0≤(m:ℝ)^(-A):=Real.rpow_nonneg qbr.le _
 have qz:0≤4 * |C₁| * 20^ A':=by positivity
 have hN0:0≤2*(N₀:ℝ)^ A:=by positivity
 by_cases hn:N₀≤ n
 swap
 ·
    have h2:=Zap (n:=n) ql
    have qr:(m:ℝ)≤ N₀:=by exact_mod_cast (by omega:m≤ N₀)
    have h1:(N₀:ℝ)^(-A)≤(m:ℝ)^(-A):=Real.rpow_le_rpow_of_nonpos qbr qr (by linarith)
    have h3:(N₀:ℝ)^ A*(N₀:ℝ)^(-A)=1:=by
     rw [← Real.rpow_add (by linarith)]; simp
    have h4:2≤2*(N₀:ℝ)^ A*(m:ℝ)^(-A):=by
     have:0≤(N₀:ℝ)^ A:=by positivity
     nlinarith
    nlinarith [mul_nonneg qz hrm]
 obtain ⟨qjx,hM⟩:=hN₀ n hn
 set M:=⌈c* Real.log n⌉₊ with qa0
 have hnL:n≤ Nat.log 2 (3^ n) :=
    Nat.le_log_of_pow_le (by norm_num) (Nat.pow_le_pow_left (by norm_num) n)
 set T:=Nat.log 2 (3^ n)-2* M-1 with ql0
 have hL:T+2* M+1= Nat.log 2 (3^ n):=by omega
 have qlj:9* n≤10* m:=by
    have:((9* n:ℕ):ℝ)≤((10* m:ℕ):ℝ):=by push_cast; linarith
    exact_mod_cast this
 set x:ℝ:=(n:ℝ) with hx
 have qay:(0:ℝ) < x:=by rw [hx]; exact_mod_cast (by omega:0 < n)
 have hx1:(1:ℝ)≤ x:=by rw [hx]; exact_mod_cast (by omega:1≤ n)
 set Bd:ℝ := |C₁| * (x/20)^(-A')*2^(M+1) with hBd
 have qja : Zs4 m (Znm n) ≤
     ∑ p∈ Zsq n T M,Zs4 m (gkl n T M p.1 p.2)+ Zs4 m (Zs9 n T M):=by
    rw [Ziz n T M]
    exact (Zkl _ _).trans (add_le_add (Zj6 _ _) le_rfl)
 have hg:∀ p∈ Zsq n T M,Zs4 m (gkl n T M p.1 p.2)≤ Bd:=by
    intro p hp
    simp only [Zsq,mem_product,mem_filter,mem_range,mem_Ioc] at hp
    obtain ⟨⟨hk1,hk⟩,hTl,hl⟩:=hp
    exact Zme qk7.le H qjx (by omega) hk ql qlj hl hTl hL
 have hr : Zs4 m (Zs9 n T M) ≤ 2 * (3 * n * Real.exp (-(M : ℝ) / 512)) :=
    (Zer ql (Zj5 n T M)).trans
     (by gcongr; exact Zjv (by omega) hL)
 have hBd0:0≤ Bd:=by positivity
 have hsumg : ∑ p ∈ Zsq n T M, Zs4 m (gkl n T M p.1 p.2) ≤ x ^ 2 * Bd := by
    refine (sum_le_sum hg).trans ?_
    rw [sum_const,nsmul_eq_mul]
    gcongr
    have q4:=Zh6 n T M
    have hMn:M≤ n:=by omega
    have:((Zsq n T M).card:ℝ)≤((n* n:ℕ):ℝ):=by
     exact_mod_cast q4.trans (Nat.mul_le_mul_left _ hMn)
    rw [hx]; push_cast at this; nlinarith
 have qet:Real.exp (-(M:ℝ)/512)≤ x^(-(A+3)):=by
    rw [Real.rpow_def_of_pos qay]
    apply Real.exp_le_exp.mpr
    have h:=Nat.le_ceil (c* Real.log x)
    rw [← qa0] at h
    have:(A+3)* Real.log x≤(M:ℝ)/512:=by rw [hc] at h; linarith
    nlinarith
 have h2M:(2:ℝ)^(M+1)≤4* x^ β:=by
    have hl0:0≤ c* Real.log x:=mul_nonneg qev.le (Real.log_nonneg hx1)
    have qhr:(M:ℝ) < c* Real.log x+1:=Nat.ceil_lt_add_one hl0
    have e1:(2:ℝ)^ M= Real.exp (Real.log 2* M):=by
     rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
    have e2:x^ β= Real.exp (Real.log x* β):=Real.rpow_def_of_pos qay _
    have qhw:0 < Real.log 2:=Real.log_pos (by norm_num)
    have : (2 : ℝ) ^ M ≤ 2 * x ^ β := by
     rw [e1,e2]
     have:Real.exp (Real.log 2* M)≤ Real.exp (Real.log 2+ Real.log x* β):=by
        apply Real.exp_le_exp.mpr
        rw [hβ]
        nlinarith
     rw [Real.exp_add,Real.exp_log (by norm_num)] at this
     exact this
    rw [pow_succ]; linarith
 have hrp : (x / 20) ^ (-A') = 20 ^ A' * x ^ (-A') := by
    rw [div_eq_mul_inv, Real.mul_rpow qay.le (by norm_num), Real.inv_rpow (by norm_num),
     Real.rpow_neg (by norm_num:(0:ℝ)≤20),inv_inv]
    ring
 have qg5:x^2* x^(-A')* x^ β= x^(-A):=by
    rw [← Real.rpow_natCast,← Real.rpow_add qay,← Real.rpow_add qay]
    congr 1; rw [hA']; push_cast; ring
 have hpow2 : x * x ^ (-(A + 3)) ≤ x ^ (-A) := by
    have:x* x^(-(A+3))= x^(-A-2):=by
     rw [show -A-2=1+(-(A+3)) by ring,Real.rpow_add qay,Real.rpow_one]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
 have hxm:x^(-A)≤(m:ℝ)^(-A) :=
    Real.rpow_le_rpow_of_nonpos qbr (by rw [hx]; exact_mod_cast ql) (by linarith)
 have qbf:x^2* Bd≤4 * |C₁| * 20^ A'* x^(-A):=by
    rw [hBd,hrp,← qg5]
    have hxA':0≤ x^(-A'):=Real.rpow_nonneg qay.le _
    have h20:0≤(20:ℝ)^ A':=by positivity
    calc x ^ 2 * (|C₁| * (20 ^ A' * x ^ (-A')) * 2 ^ (M + 1))
        ≤ x^2*(|C₁| * (20^ A'* x^(-A'))*(4* x^ β)):=by gcongr
     _=4 * |C₁| * 20^ A'*(x^2* x^(-A')* x^ β):=by ring
 have qma:2*(3*(n:ℝ)* Real.exp (-(M:ℝ)/512))≤6* x^(-A):=by
    rw [← hx]
    have:=mul_le_mul_of_nonneg_left qet qay.le
    nlinarith
 calc Zs4 m (Znm n)
     ≤ x^2* Bd+2*(3* n* Real.exp (-(M:ℝ)/512)):=by linarith
    _≤4 * |C₁| * 20^ A'* x^(-A)+6* x^(-A):=add_le_add qbf qma
    _=(4 * |C₁| * 20^ A'+6)* x^(-A):=by ring
    _≤(4 * |C₁| * 20^ A'+6)*(m:ℝ)^(-A):=by gcongr
    _ ≤ (4 * |C₁| * 20^ A'+6+2*(N₀:ℝ)^ A)*(m:ℝ)^(-A):=by
        nlinarith [mul_nonneg hN0 hrm]
theorem Zel:Zdv:=fun h =>
 Zcq (Zm h)
theorem Zf (h5:Zdx) (h7:Zp0):TaoTheorem :=
 Zq h5 Zel h7
end TaoCollatz
end Tao_Sec6

section Tao_Sec5Harmonic
open Finset
namespace TaoCollatz
noncomputable def Zrp (q r:ℕ) (A B:ℝ):ℝ :=
 ∑ N∈(Icc ⌈A⌉₊ ⌊B⌋₊).filter (fun N=>N% q= r),(1:ℝ)/ N
lemma Zjj (q r:ℕ) (hq:0 < q) (t₀:ℕ) (h0:0 < q* t₀+ r) :
    ∀ t₁, t₀≤ t₁ →
      Real.log (((q* t₁+ r:ℕ):ℝ)/(q* t₀+ r:ℕ))/ q ≤
        ∑ t∈ Ico t₀ t₁,(1:ℝ)/(q* t+ r:ℕ) ∧
      ∑ t ∈ Ico t₀ t₁, (1 : ℝ) / (q * t + r : ℕ) ≤
        Real.log (((q* t₁+ r:ℕ):ℝ)/(q* t₀+ r:ℕ))/ q +
          1/(q* t₀+ r:ℕ)-1/(q* t₁+ r:ℕ):=by
  intro t₁ ht
  induction t₁,ht using Nat.le_induction with
  | base=>simp
  | succ t ht ih =>
    rw [sum_Ico_succ_top ht]
    have qw:(0:ℝ) < (q:ℝ):=by exact_mod_cast hq
    have hu0:(0:ℝ) < ((q* t₀+ r:ℕ):ℝ):=by exact_mod_cast h0
    have hu:(0:ℝ) < ((q* t+ r:ℕ):ℝ):=by
      have:q* t₀+ r≤ q* t+ r:=by nlinarith
      exact_mod_cast (show 0 < q* t+ r by omega)
    set u:=((q* t+ r:ℕ):ℝ)
    have hu':((q*(t+1)+ r:ℕ):ℝ)= u+ q:=by simp only [u]; push_cast; ring
    rw [hu']
    have qac : Real.log ((u + q) / ((q * t₀ + r : ℕ) : ℝ)) =
        Real.log (u/((q* t₀+ r:ℕ):ℝ))+ Real.log ((u+ q)/ u):=by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    rw [qac]
    have hl1:Real.log ((u+ q)/ u)≤ q/ u:=by
      have:=Real.log_le_sub_one_of_pos (show 0 < (u+ q)/ u by positivity)
      have e:(u+ q)/ u-1= q/ u:=by field_simp; ring
      linarith
    have hl2:q/(u+ q)≤ Real.log ((u+ q)/ u):=by
      have:=Real.one_sub_inv_le_log_of_pos (show 0 < (u+ q)/ u by positivity)
      have e:1-((u+ q)/ u)⁻¹= q/(u+ q):=by field_simp; ring
      linarith
    obtain ⟨ih1,ih2⟩:=ih
    constructor
    · have:Real.log ((u+ q)/ u)/ q≤1/ u:=by
        rw [div_le_iff₀ qw]; rw [div_mul_eq_mul_div,one_mul]; exact hl1
      rw [add_div]; linarith
    · have:1/(u+ q)≤ Real.log ((u+ q)/ u)/ q:=by
        rw [le_div_iff₀ qw]; rw [div_mul_eq_mul_div,one_mul]; exact hl2
      rw [add_div]; linarith
lemma Zod (q r:ℕ) (hq:0 < q) (hr:r < q) {A B:ℝ} (hA:(q:ℝ)≤ A) (hAB:A≤ B) :
    Zrp q r A B=∑ t∈ Ico ⌈(A- r)/ q⌉₊ (⌊(B- r)/ q⌋₊+1),(1:ℝ)/(q* t+ r:ℕ):=by
  have qw:(0:ℝ) < q:=by exact_mod_cast hq
  have hrq:(r:ℝ) < q:=by exact_mod_cast hr
  have qx:0≤(B- r)/ q:=div_nonneg (by linarith) qw.le
  have hA0:0≤(A- r)/ q:=div_nonneg (by linarith) qw.le
  unfold Zrp
  have qgm:(Icc ⌈A⌉₊ ⌊B⌋₊).filter (fun N=>N% q= r) =
      (Ico ⌈(A- r)/ q⌉₊ (⌊(B- r)/ q⌋₊+1)).image (fun t=>q* t+ r):=by
    ext N
    simp only [mem_filter,mem_Icc,mem_image,mem_Ico]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      refine ⟨N/ q,⟨?_,?_⟩,?_⟩
      · rw [Nat.ceil_le,div_le_iff₀ qw]
        have:=Nat.ceil_le.mp h1
        have e:((N:ℕ):ℝ)= q*(N/ q:ℕ)+ r:=by
          rw [← h3]; exact_mod_cast (Nat.div_add_mod N q).symm
        linarith
      · rw [Nat.lt_add_one_iff,Nat.le_floor_iff qx,le_div_iff₀ qw]
        have:=(Nat.le_floor_iff (by linarith)).mp h2
        have e:((N:ℕ):ℝ)= q*(N/ q:ℕ)+ r:=by
          rw [← h3]; exact_mod_cast (Nat.div_add_mod N q).symm
        linarith
      · rw [← h3]; exact Nat.div_add_mod N q
    · rintro ⟨t,⟨h1,h2⟩,rfl⟩
      rw [Nat.ceil_le,div_le_iff₀ qw] at h1
      rw [Nat.lt_add_one_iff,Nat.le_floor_iff qx,le_div_iff₀ qw] at h2
      refine ⟨⟨?_,?_⟩,?_⟩
      · rw [Nat.ceil_le]; push_cast; linarith
      · rw [Nat.le_floor_iff (by linarith)]; push_cast; linarith
      · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  rw [qgm,sum_image]
  intro a _ b _ h
  simp only at h
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)
theorem Zib (q r:ℕ) (hq:0 < q) (hr:r < q) {A B:ℝ} (hA:(q:ℝ)≤ A)
   (hAB:A≤ B):Zrp q r A B≤ Real.log (B/ A)/ q+2/ A:=by
  have qw:(0:ℝ) < q:=by exact_mod_cast hq
  have hrq:(r:ℝ) < q:=by exact_mod_cast hr
  have qe2:0 < A:=by linarith
  rw [Zod q r hq hr hA hAB]
  set t₀:=⌈(A- r)/ q⌉₊
  set t₁:=⌊(B- r)/ q⌋₊+1
  have qx:0≤(B- r)/ q:=div_nonneg (by linarith) qw.le
  have hA0:0≤(A- r)/ q:=div_nonneg (by linarith) qw.le
  have ht0:A≤ q* t₀+ r:=by
   have:=Nat.le_ceil ((A- r)/ q); rw [div_le_iff₀ qw] at this; linarith
  have qpn:(q* t₁+ r:ℝ)≤ B+ q:=by
   have:=Nat.floor_le qx; rw [le_div_iff₀ qw] at this
   simp only [t₁]; push_cast; linarith
  have qjs:B < q* t₁+ r:=by
   have:=Nat.lt_floor_add_one ((B- r)/ q); rw [div_lt_iff₀ qw] at this
   simp only [t₁]; push_cast; linarith
  have h01:t₀≤ t₁:=by
   have h1:=Nat.ceil_lt_add_one hA0
   have h2:=Nat.lt_floor_add_one ((B- r)/ q)
   have:(A- r)/ q≤(B- r)/ q:=div_le_div_of_nonneg_right (by linarith) qw.le
   have:(t₀:ℝ) < t₁+1:=by simp only [t₁]; push_cast; linarith
   exact_mod_cast Nat.lt_add_one_iff.mp (by exact_mod_cast this)
  have qd:0 < q* t₀+ r:=by
   have:(0:ℝ) < q* t₀+ r:=by linarith
   exact_mod_cast this
  obtain ⟨-,h2⟩:=Zjj q r hq t₀ qd t₁ h01
  push_cast at h2 ⊢
  have hu1:0 < (q:ℝ)* t₁+ r:=by linarith
  have qm:Real.log ((q* t₁+ r)/(q* t₀+ r))≤ Real.log (B/ A)+ q/ B:=by
   have hB:0 < B:=by linarith
   calc Real.log ((q* t₁+ r)/(q* t₀+ r))≤ Real.log ((B+ q)/ A):=by
         apply Real.log_le_log (div_pos hu1 (by linarith))
         exact div_le_div₀ (by linarith) qpn qe2 ht0
      _= Real.log (B/ A)+ Real.log (1+ q/ B):=by
         rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      _≤ Real.log (B/ A)+ q/ B:=by
         have:=Real.log_le_sub_one_of_pos (show 0 < 1+ q/ B by positivity); linarith
  have h3:1/(q* t₀+ r:ℝ)≤1/ A:=one_div_le_one_div_of_le qe2 ht0
  have h4:0≤1/(q* t₁+ r:ℝ):=by positivity
  have h5:(q/ B)/ q≤1/ A:=by
   rw [div_div,mul_comm,← div_div,div_self qw.ne']
   exact one_div_le_one_div_of_le qe2 hAB
  have h6:Real.log ((q* t₁+ r)/(q* t₀+ r))/ q≤ Real.log (B/ A)/ q+(q/ B)/ q:=by
   rw [← add_div]; exact div_le_div_of_nonneg_right qm qw.le
  have:2/ A=1/ A+1/ A:=by ring
  linarith
theorem Zhp (q r:ℕ) (hq:0 < q) (hr:r < q) {A B:ℝ} (hA:(q:ℝ)≤ A)
   (hAB:A≤ B):Real.log (B/ A)/ q-1/ A≤ Zrp q r A B:=by
  have qw:(0:ℝ) < q:=by exact_mod_cast hq
  have hrq:(r:ℝ) < q:=by exact_mod_cast hr
  have qe2:0 < A:=by linarith
  rw [Zod q r hq hr hA hAB]
  set t₀:=⌈(A- r)/ q⌉₊
  set t₁:=⌊(B- r)/ q⌋₊+1
  have qx:0≤(B- r)/ q:=div_nonneg (by linarith) qw.le
  have hA0:0≤(A- r)/ q:=div_nonneg (by linarith) qw.le
  have ht0:A≤ q* t₀+ r:=by
   have:=Nat.le_ceil ((A- r)/ q); rw [div_le_iff₀ qw] at this; linarith
  have qoz:(q* t₀+ r:ℝ) < A+ q:=by
   have:=Nat.ceil_lt_add_one hA0; rw [← sub_lt_iff_lt_add,lt_div_iff₀ qw] at this
   nlinarith
  have qjs:B < q* t₁+ r:=by
   have:=Nat.lt_floor_add_one ((B- r)/ q); rw [div_lt_iff₀ qw] at this
   simp only [t₁]; push_cast; linarith
  have h01:t₀≤ t₁:=by
   have h1:=Nat.ceil_lt_add_one hA0
   have h2:=Nat.lt_floor_add_one ((B- r)/ q)
   have:(A- r)/ q≤(B- r)/ q:=div_le_div_of_nonneg_right (by linarith) qw.le
   have:(t₀:ℝ) < t₁+1:=by simp only [t₁]; push_cast; linarith
   exact_mod_cast Nat.lt_add_one_iff.mp (by exact_mod_cast this)
  have qd:0 < q* t₀+ r:=by
   have:(0:ℝ) < q* t₀+ r:=by linarith
   exact_mod_cast this
  obtain ⟨h1, -⟩:=Zjj q r hq t₀ qd t₁ h01
  push_cast at h1 ⊢
  have qm:Real.log (B/ A)- q/ A≤ Real.log ((q* t₁+ r)/(q* t₀+ r)):=by
   have hB:0 < B:=by linarith
   calc Real.log (B/ A)- q/ A≤ Real.log (B/ A)- Real.log (1+ q/ A):=by
         have:=Real.log_le_sub_one_of_pos (show 0 < 1+ q/ A by positivity); linarith
      _= Real.log (B/(A+ q)):=by
         rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
      _≤ _:=by
         apply Real.log_le_log (by positivity)
         exact div_le_div₀ (by linarith) qjs.le (by linarith) qoz.le
  have h5:(q/ A)/ q=1/ A:=by field_simp
  have h6:Real.log (B/ A)/ q-(q/ A)/ q≤ Real.log ((q* t₁+ r)/(q* t₀+ r))/ q:=by
   rw [← sub_div]; exact div_le_div_of_nonneg_right qm qw.le
  linarith
lemma Zb9 (y:ℝ) :
  ∑ N∈ Zjk y,(1:ℝ)/ N= Zrp 2 1 y (y^ Zr9):=by
 unfold Zjk Zrp
 congr 1
 exact filter_congr fun N _=>Nat.odd_iff
end TaoCollatz
end Tao_Sec5Harmonic

section Tao_Sec5Prob
open Finset
namespace TaoCollatz
def Zok (n N:ℕ):Fin n→ ℕ:=fun i=>(Zqb n N).getD i 0-1
lemma Zdo {n N:ℕ} (hN:Odd N):Zqr (Zok n N)= Zqb n N:=by
 apply List.ext_getElem
 · simp [Zfg,Zff]
 · intro i h1 h2
   simp only [Zqr,Zok,List.getElem_ofFn]
   have hi:i < (Zqb n N).length:=h2
   rw [List.getD_eq_getElem _ _ hi]
   have:=Zkn hN _ (List.getElem_mem hi)
   omega
theorem Zjf (R:Finset ℕ) (w:ℕ→ ℝ) (hR:∀ N∈ R,Odd N) (hw:∀ N∈ R,0≤ w N)
    (n:ℕ) (K:ℝ) (hK:∀ Fs:Finset (Fin n→ ℕ),∑ f∈ Fs,|Zss R w n f- Zlq f| ≤ K)
    (Q:List ℕ→ Prop) [DecidablePred Q] :
    ∑ N∈ R.filter (fun N=>Q (Zqb n N)),w N ≤
      K+∑' f:Fin n→ ℕ,if Q (Zqr f) then Zlq f else 0:=by
  classical
  set Fs:=R.image (Zok n)
  have h1:∑ N∈ R.filter (fun N=>Q (Zqb n N)),w N =
      ∑ f∈ Fs,if Q (Zqr f) then Zss R w n f else 0:=by
    rw [← sum_fiberwise_of_maps_to (s:=R.filter (fun N=>Q (Zqb n N))) (t:=Fs)
      (g:=Zok n) (fun N hN=>mem_image_of_mem _ (mem_filter.mp hN).1)]
    refine sum_congr rfl fun f _=>?_
    unfold Zss
    rw [filter_filter]
    split_ifs with hQ
    · congr 1; refine filter_congr fun N hN=>?_
      constructor
      · rintro ⟨-,rfl⟩; exact (Zdo (hR N hN)).symm
      · intro h
        have e:Zok n N= f:=Zch (by rw [Zdo (hR N hN),h])
        refine ⟨?_,e⟩
        rw [← e,Zdo (hR N hN)] at hQ; exact hQ
    · rw [sum_eq_zero]; intro N hN
      obtain ⟨h1,rfl⟩:=(mem_filter.mp hN).2
      exact absurd (by rw [Zdo (hR N (mem_filter.mp hN).1)]; exact h1) hQ
  rw [h1]
  have h2:∀ f∈ Fs,(if Q (Zqr f) then Zss R w n f else 0) ≤
      |Zss R w n f- Zlq f| + if Q (Zqr f) then Zlq f else 0:=by
    intro f _
    split_ifs
    · linarith [le_abs_self (Zss R w n f- Zlq f)]
    · simp
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib]
  refine add_le_add (hK Fs) ?_
  exact Summable.sum_le_tsum _ (fun f _=>Zep _ f) (Zcw _)
lemma Zd1 (y:ℝ):∀ N∈ Zjk y,Odd N:=fun N hN=>(mem_filter.mp hN).2
noncomputable def Zsn (y:ℝ) (N:ℕ):ℝ:=(1/ N)/∑ M∈ Zjk y,(1:ℝ)/ M
open Classical in
lemma Zbd (y:ℝ) (P:ℕ→ Prop) [DecidablePred P] :
  Zqc (Zjk y) P=∑ N∈(Zjk y).filter P,Zsn y N:=by
 simp only [Zqc,Zsn,sum_filter,sum_div]
 refine sum_congr rfl fun N _=>?_
 split_ifs <;> simp
theorem Zhr {y : ℝ} (n' : ℕ) (hn' : 1 ≤ n') (hy : (2 : ℝ) ^ n' ≤ y)
    (hyα:y≤ y^ Zr9) (hS:4*((2:ℝ)^ n')^2≤ y* Zrp 2 1 y (y^ Zr9)) :
    ∑ b ∈ (range (2 ^ n')).filter Odd,
      |(∑ N ∈ (Zjk y).filter (fun N => N % 2 ^ n' = b), Zsn y N) -
        (2:ℝ)^(1-(n':ℤ))| ≤ (2:ℝ)^(-(n':ℤ)):=by
  set q:ℕ:=2^ n'
  have hq2 : 2 ≤ q := by
    calc 2=2^1:=rfl
      _≤2^ n':=Nat.pow_le_pow_right (by norm_num) hn'
  have hqR:(q:ℝ)=(2:ℝ)^ n':=by simp [q]
  have hq0:(0:ℝ) < q:=by rw [hqR]; positivity
  have hy0:0 < y:=lt_of_lt_of_le (by positivity) hy
  set S:=Zrp 2 1 y (y^ Zr9)
  have q5:0 < S:=by
    have:0 < y* S:=lt_of_lt_of_le (by positivity) hS
    exact pos_of_mul_pos_right this hy0.le
  set ℓ:=Real.log (y^ Zr9/ y)
  have hy2:((2:ℕ):ℝ)≤ y:=by
    have:(2:ℝ)≤ q:=by exact_mod_cast hq2
    rw [hqR] at this; push_cast; linarith
  have hSu:=Zib 2 1 (by norm_num) (by norm_num) hy2 hyα
  have hSl:=Zhp 2 1 (by norm_num) (by norm_num) hy2 hyα
  have qj : ∀ b ∈ (range q).filter Odd,
      |(∑ N ∈ (Zjk y).filter (fun N => N % q = b), Zsn y N) -
        (2:ℝ)^(1-(n':ℤ))| ≤ 4/(y* S):=by
    intro b hb
    obtain ⟨hbq,qlz⟩:=mem_filter.mp hb
    have qjt:b < q:=mem_range.mp hbq
    have qg : ∑ N ∈ (Zjk y).filter (fun N => N % q = b), Zsn y N =
        Zrp q b y (y^ Zr9)/ S:=by
      unfold Zsn
      rw [Zb9,← sum_div]
      unfold Zrp
      congr 1
      unfold Zjk
      rw [filter_filter]
      congr 1
      refine filter_congr fun N _=>⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
      have : N % 2 = b % 2 := by
        rw [← h, show q = 2 * 2 ^ (n' - 1) by
          simp only [q]; rw [← pow_succ']; congr 1; omega]
        exact (Nat.mod_mul_right_mod N 2 _).symm
      rw [Nat.odd_iff,this,← Nat.odd_iff]; exact qlz
    have hqy:((q:ℕ):ℝ)≤ y:=by rw [hqR]; exact hy
    have hu:=Zib q b (by omega) qjt hqy hyα
    have hl:=Zhp q b (by omega) qjt hqy hyα
    have e2:(2:ℝ)^(1-(n':ℤ))=2/ q:=by
      rw [zpow_sub₀ two_ne_zero,zpow_one,zpow_natCast,hqR]
    rw [qg, e2, div_sub_div _ _ q5.ne' hq0.ne', abs_div, abs_of_pos (mul_pos q5 hq0),
      div_le_div_iff₀ (mul_pos q5 hq0) (mul_pos hy0 q5)]
    have qof:(2:ℝ)≤ q:=by exact_mod_cast hq2
    have hA : |Zrp q b y (y ^ Zr9) * q - S * 2| ≤ 4 * q / y := by
      have hl' : ℓ - q / y ≤ Zrp q b y (y ^ Zr9) * q :=
        calc ℓ- q/ y=(ℓ/ q-1/ y)* q:=by field_simp
          _≤ _:=mul_le_mul_of_nonneg_right hl hq0.le
      have hu' : Zrp q b y (y ^ Zr9) * q ≤ ℓ + 2 * q / y :=
        calc _≤(ℓ/ q+2/ y)* q:=mul_le_mul_of_nonneg_right hu hq0.le
          _= ℓ+2* q/ y:=by field_simp
      have h2l : ℓ - 2 / y ≤ S * 2 :=
        calc ℓ-2/ y=(ℓ/((2:ℕ):ℝ)-1/ y)*2:=by push_cast; field_simp
          _≤ S*2:=mul_le_mul_of_nonneg_right hSl (by norm_num)
      have h2u : S * 2 ≤ ℓ + 4 / y :=
        calc S*2≤(ℓ/((2:ℕ):ℝ)+2/ y)*2:=mul_le_mul_of_nonneg_right hSu (by norm_num)
          _= ℓ+4/ y:=by push_cast; field_simp; ring
      have hqy':4/ y≤2* q/ y:=by
        apply div_le_div_of_nonneg_right _ hy0.le; linarith
      have hqy'':2/ y≤ q/ y:=div_le_div_of_nonneg_right qof hy0.le
      have e1:4* q/ y=2* q/ y+2* q/ y:=by ring
      have e3:2* q/ y= q/ y+ q/ y:=by ring
      rw [abs_le]; constructor <;> linarith
    calc |Zrp q b y (y^ Zr9)* q- S*2| * (y* S)≤4* q/ y*(y* S) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _=4*(S* q):=by field_simp
  calc _ ≤ ∑ b ∈ (range q).filter Odd, 4 / (y * S) := sum_le_sum qj
    _ ≤ ∑ b ∈ range q, 4 / (y * S) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
    _= q*(4/(y* S)):=by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (-(n' : ℤ)) := by
        rw [zpow_neg,zpow_natCast,← hqR]
        rw [← hqR] at hS
        have e:(q:ℝ)*(4/(y* S))=4* q/(y* S):=by ring
        rw [e,div_le_iff₀ (by positivity)]
        calc 4*(q:ℝ)=(q:ℝ)⁻¹*(4* q^2):=by field_simp
          _≤(q:ℝ)⁻¹*(y* S):=by gcongr
theorem Zcb (h19:Zq1) :
    ∃ C c₁:ℝ,0 < c₁∧∀ (n:ℕ) (y:ℝ),1≤ n→(2:ℝ)^(3* n)≤ y→ y≤ y^ Zr9 →
      4*((2:ℝ)^(3* n))^2≤ y* Zrp 2 1 y (y^ Zr9) →
      ∀ (Q:List ℕ→ Prop) [DecidablePred Q],
        Zqc (Zjk y) (fun N=>Q (Zqb n N)) ≤
         C*(2:ℝ)^(-(c₁* n))+∑' f:Fin n→ ℕ,if Q (Zqr f) then Zlq f else 0:=by
 obtain ⟨C,c₁,hc₁,h⟩:=h19 1 one_pos
 refine ⟨C,c₁,hc₁,fun n y hn hy hyα hS Q _=>?_⟩
 classical
 have hy0:0 < y:=lt_of_lt_of_le (by positivity) hy
 have q5:0 < Zrp 2 1 y (y^ Zr9):=by
    have:0 < y* Zrp 2 1 y (y^ Zr9):=lt_of_lt_of_le (by positivity) hS
    exact pos_of_mul_pos_right this hy0.le
 have hw0:∀ N∈ Zjk y,0≤ Zsn y N:=fun N _=>by
    unfold Zsn; rw [Zb9]; positivity
 have hw1:∑ N∈ Zjk y,Zsn y N=1:=by
    unfold Zsn; rw [← sum_div,div_self]; rw [Zb9]; exact q5.ne'
 have qlc:=Zhr (3* n) (by omega) hy hyα hS
 have hK:=fun Fs=>h n (3* n) (by push_cast; linarith) (Zjk y) (Zsn y)
    (Zd1 y) hw0 hw1 qlc Fs
 rw [Zbd]
 exact Zjf _ _ (Zd1 y) hw0 n _ hK Q
lemma Zdt (f:Fin n→ ℕ):Zqr (fun i=>f (Fin.rev i))=(Zqr f).reverse:=by
 unfold Zqr
 rw [List.ofFn_eq_map,List.ofFn_eq_map,← List.map_reverse,List.finRange_reverse,List.map_map]
 rfl
lemma Za5 (f:Fin n→ ℕ):Zlq (fun i=>f (Fin.rev i))= Zlq f:=by
 unfold Zlq; rw [Zdt,List.sum_reverse]
lemma Zi9 (n i:ℕ) (hi:i≤ n) (Q:List ℕ→ Prop) [DecidablePred Q] :
  ∑' f:Fin n→ ℕ,(if Q ((Zqr f).take i) then Zlq f else 0) =
      ∑' h:Fin i→ ℕ,if Q (Zqr h) then Zlq h else 0:=by
 have e:∀ h:Fin i→ ℕ,Q (Zqr h)↔ Q ((Zpw (fun j=>h (Fin.rev j)))):=by
  intro h; unfold Zpw; rw [Zdt,List.reverse_reverse]
 let ε:(Fin n→ ℕ) ≃ (Fin n→ ℕ) :=
  ⟨fun f j=>f (Fin.rev j),fun f j=>f (Fin.rev j),fun f=>by simp,fun f=>by simp⟩
 let εi:(Fin i→ ℕ) ≃ (Fin i→ ℕ) :=
  ⟨fun f j=>f (Fin.rev j),fun f j=>f (Fin.rev j),fun f=>by simp,fun f=>by simp⟩
 rw [← ε.tsum_eq,← εi.tsum_eq]
 have:=Zlp n i hi Q
 simp only [Zpw] at this
 simp only [ε,εi,Equiv.coe_fn_mk,Zdt,Za5]
 convert this using 3 <;> exact if_congr Iff.rfl rfl rfl
def Zrg (lam:ℝ) (n:ℕ) (l:List ℕ):Prop :=
 ∃ i≤ n,lam < |((l.take i).sum:ℝ)-2* i|
lemma Zfy {n:ℕ} (P:(Fin n→ ℕ)→ Prop) [DecidablePred P] {B:ℝ}
  (h:∀ s:Finset (Fin n→ ℕ),∑ f∈ s,(if P f then Zlq f else 0)≤ B) :
  ∑' f,(if P f then Zlq f else 0)≤ B :=
 Real.tsum_le_of_sum_le (fun f=>Zep _ f) h
lemma Zi2 (i:ℕ) {lam:ℝ} (hl:0≤ lam) :
  ∑' h : Fin i → ℕ, (if lam < |((Zqr h).sum : ℝ) - 2 * i| then Zlq h else 0) ≤
      2* Gn i (lam/8):=by
 classical
 refine Zfy _ fun s=>?_
 have hu:=Zec s hl
 have hl':=Zd2 s hl
 rw [sum_filter] at hu hl'
 calc _ ≤ ∑ h ∈ s, ((if 2 * (i : ℝ) + lam ≤ (Zqr h).sum then Zlq h else 0) +
       (if ((Zqr h).sum:ℝ)≤2* i- lam then Zlq h else 0)):=by
       refine sum_le_sum fun h _=>?_
       have:=Zcp h
       split_ifs with h1 h2 h3 <;> first | linarith |
          (rcases lt_abs.mp h1 with h4 | h4 <;> linarith)
  _≤ _:=by rw [sum_add_distrib]; linarith
lemma Zpt {i n:ℕ} (hi:1≤ i) (hin:i≤ n) (t:ℝ) :
  Gn i t≤ Real.exp (-(t^2/ n))+ Real.exp (-t):=by
 unfold Gn
 gcongr
open Classical in
theorem Zfp (n : ℕ) {lam : ℝ} (hl : 0 ≤ lam) :
    ∑' f : Fin n → ℕ, (if Zrg lam n (Zqr f) then Zlq f else 0) ≤
      2* n*(Real.exp (-((lam/8)^2/ n))+ Real.exp (-(lam/8))):=by
  classical
  refine Zfy _ fun s=>?_
  calc ∑ f ∈ s, (if Zrg lam n (Zqr f) then Zlq f else 0)
      ≤ ∑ f ∈ s, ∑ i ∈ Icc 1 n,
          (if lam < |(((Zqr f).take i).sum:ℝ)-2* i| then Zlq f else 0):=by
        refine sum_le_sum fun f _=>?_
        split_ifs with hb
        · obtain ⟨i, hin, hi⟩ := hb
          have hi1:1≤ i:=by
            rcases Nat.eq_zero_or_pos i with rfl | h
            · simp at hi; linarith
            · exact h
          have qak:i∈ Icc 1 n:=mem_Icc.mpr ⟨hi1,hin⟩
          calc Zlq f= if lam < |(((Zqr f).take i).sum:ℝ)-2* i| then
                Zlq f else 0:=by rw [if_pos hi]
            _ ≤ _ := single_le_sum (f := fun i =>
                if lam < |(((Zqr f).take i).sum:ℝ)-2* i| then Zlq f else 0)
                (fun j _=>Zep _ f) qak
        · exact sum_nonneg fun _ _=>Zep _ f
    _ = ∑ i ∈ Icc 1 n, ∑ f ∈ s,
          (if lam < |(((Zqr f).take i).sum:ℝ)-2* i| then Zlq f else 0) :=
        sum_comm
    _ ≤ ∑ i ∈ Icc 1 n, 2 * (Real.exp (-((lam / 8) ^ 2 / n)) + Real.exp (-(lam / 8))) := by
        refine sum_le_sum fun i hi=>?_
        obtain ⟨hi1,hin⟩:=mem_Icc.mp hi
        have h1 := Summable.sum_le_tsum s (fun f _ => Zep _ f)
          (Zcw (fun f:Fin n→ ℕ =>
            lam < |(((Zqr f).take i).sum:ℝ)-2* i|))
        rw [Zi9 n i hin (fun l=>lam < |((l.sum:ℕ):ℝ)-2* i|)] at h1
        have h2:=Zi2 i hl
        have h3:=Zpt hi1 hin (lam/8)
        linarith
    _= _:=by rw [sum_const,Nat.card_Icc,nsmul_eq_mul]; push_cast; ring
theorem Zgx (n:ℕ) :
  ∑' f:Fin n→ ℕ,(if ((Zqr f).sum:ℝ)≤2* n- n/10 then Zlq f else 0) ≤
   Real.exp (-((n/80:ℝ)^2/ n))+ Real.exp (-(n/80:ℝ)):=by
 classical
 refine Zfy _ fun s=>?_
 have:=Zd2 s (lam:=n/10) (by positivity)
 rw [sum_filter] at this
 unfold Gn at this
 convert this using 3 <;> ring
end TaoCollatz
end Tao_Sec5Prob

section Tao_Sec5Det
open Finset
namespace TaoCollatz
lemma Zkc (i j:ℕ):∀ N,Zqb (i+ j) N= Zqb i N ++ Zqb j (syr^[i] N):=by
 induction i with
 | zero=>intro N; simp [Zqb]
 | succ i ih =>
   intro N
   rw [show i+1+ j=(i+ j)+1 by omega]
   simp only [Zqb,ih,Function.iterate_succ_apply,List.cons_append]
lemma Zia {i n:ℕ} (h:i≤ n) (N:ℕ):(Zqb n N).take i= Zqb i N:=by
 obtain ⟨j,rfl⟩:∃ j,n= i+ j:=⟨n- i,by omega⟩
 rw [Zkc,List.take_left' (Zff _ _)]
noncomputable def c43:ℝ:=Real.log (4/3)
lemma Zqm:0 < c43:=Real.log_pos (by norm_num)
lemma Zl3:c43 < 1:=by
 have:=Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num)
 unfold c43; linarith
lemma Zrm:c43=2* Real.log 2- Real.log 3:=by
 unfold c43
 rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
 push_cast; ring
lemma Zgq {N:ℕ} (hN:0 < N) (i:ℕ) :
    Real.log N+ i* Real.log 3-(Zqb i N).sum* Real.log 2≤ Real.log (syr^[i] N):=by
 have h:=Zfh i N
 set s:=(Zqb i N).sum
 have qd:0 < syr^[i] N:=by
    rcases Nat.eq_zero_or_pos (syr^[i] N) with h0 | h0
    · rw [h0,mul_zero] at h; have:0 < 3^ i* N:=by positivity
      omega
    · exact h0
 have hR:(2:ℝ)^ s*(syr^[i] N:ℝ)≥3^ i* N:=by
    have:3^ i* N≤2^ s* syr^[i] N:=by rw [h]; omega
    exact_mod_cast this
 have h1:Real.log ((3:ℝ)^ i* N)≤ Real.log ((2:ℝ)^ s* syr^[i] N) :=
    Real.log_le_log (by positivity) hR
 rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at h1
 linarith
lemma Zhb {N:ℕ} (hN:0 < N) (i:ℕ) (hs:2^(Zqb i N).sum≤ N) :
    Real.log (syr^[i] N) ≤
      Real.log N+ i* Real.log 3-(Zqb i N).sum* Real.log 2+ Real.log 2:=by
 have h:=Zfh i N
 have qbe:=Zhm (Zqb i N)
 rw [Zff] at qbe
 set s:=(Zqb i N).sum
 have qd:0 < syr^[i] N:=by
    rcases Nat.eq_zero_or_pos (syr^[i] N) with h0 | h0
    · rw [h0,mul_zero] at h; have:0 < 3^ i* N:=by positivity
      omega
    · exact h0
 have hR:(2:ℝ)^ s*(syr^[i] N:ℝ)≤2*(3^ i* N):=by
    have:2^ s* syr^[i] N≤2*(3^ i* N):=by
      rw [h]; have:=Nat.mul_le_mul_left (3^ i) hs; nlinarith
    exact_mod_cast this
 have h1:Real.log ((2:ℝ)^ s* syr^[i] N)≤ Real.log (2*((3:ℝ)^ i* N)) :=
    Real.log_le_log (by positivity) hR
 rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h1
 linarith
def Zsr (lam:ℝ) (n₀ N:ℕ):Prop:=∀ i≤ n₀,|((Zqb i N).sum:ℝ)-2* i| ≤ lam
lemma Zbg (lam:ℝ) (n₀ N:ℕ):Zsr lam n₀ N↔¬ Zrg lam n₀ (Zqb n₀ N):=by
 unfold Zsr Zrg
 push_neg
 exact forall₂_congr fun i hi=>by rw [Zia hi]
lemma Zsr.mono {lam:ℝ} {n₀ N j:ℕ} (h:Zsr lam n₀ N) (hj:j≤ n₀):Zsr lam j N :=
 fun i hi=>h i (hi.trans hj)
lemma Zif {lam:ℝ} {n₀ N:ℕ} (hN:0 < N) (hg:Zsr lam n₀ N) (hl:0≤ lam)
   (q7:(2* n₀+ lam)* Real.log 2≤ Real.log N) {i:ℕ} (hi:i≤ n₀) :
   |Real.log (syr^[i] N)-(Real.log N- i* c43)| ≤ lam+1:=by
  have hgi:=abs_le.mp (hg i hi)
  have hl2:=Real.log_two_lt_d9
  have qco:0 < Real.log 2:=Real.log_pos one_lt_two
  have lo:=Zgq hN i
  have hs:2^(Zqb i N).sum≤ N:=by
   have h1:((Zqb i N).sum:ℝ)* Real.log 2≤ Real.log N:=by
      have:((Zqb i N).sum:ℝ)≤2* n₀+ lam:=by
        have:(i:ℝ)≤ n₀:=by exact_mod_cast hi
        linarith
      nlinarith
   have h2:Real.log ((2:ℝ)^(Zqb i N).sum)≤ Real.log N:=by rw [Real.log_pow]; exact h1
   have:=(Real.log_le_log_iff (by positivity) (by exact_mod_cast hN)).mp h2
   exact_mod_cast this
  have hi':=Zhb hN i hs
  rw [Zrm]
  set s:ℝ:=((Zqb i N).sum:ℝ)
  have e:Real.log N+ i* Real.log 3- s* Real.log 2-(Real.log N- i*(2* Real.log 2 -
      Real.log 3))=(2* i- s)* Real.log 2:=by ring
  have hb : |(2* i- s)* Real.log 2| ≤ lam:=by
   rw [abs_mul,abs_of_pos qco]
   have : |2*(i:ℝ)- s| ≤ lam:=by rw [abs_sub_comm]; exact hg i hi
   nlinarith [abs_nonneg (2*(i:ℝ)- s)]
  rw [abs_le] at hb ⊢
  constructor <;> nlinarith
def Zqh (x:ℝ) (N T:ℕ):Prop:=(syr^[T] N:ℝ)≤ x∧∀ i < T,x < syr^[i] N
lemma Zqh.unique {x:ℝ} {N T T':ℕ} (h:Zqh x N T) (h':Zqh x N T'):T= T':=by
 by_contra qs
 rcases lt_or_gt_of_ne qs with q9 | q9
 · linarith [h'.2 T q9,h.1]
 · linarith [h.2 T' q9,h'.1]
lemma Zqh.pass {x:ℝ} {N T:ℕ} (h:Zqh x N T):Zri x N∧ Zs8 x N= syr^[T] N:=by
 have hp:Zri x N:=⟨T,h.1⟩
 refine ⟨hp,?_⟩
 obtain ⟨T',h1,h2,h3⟩:=Zm9 hp
 rw [h1,(Zqh.unique ⟨h2,h3⟩ h)]
lemma Zg8 {x:ℝ} {N j k:ℕ} (hM:Zqh x (syr^[j] N) k)
    (qcq:∀ i < j,x < syr^[i] N):Zqh x N (j+ k):=by
  refine ⟨?_,fun i hi=>?_⟩
  · rw [add_comm,Function.iterate_add_apply]; exact hM.1
  · rcases lt_or_ge i j with h | h
    · exact qcq i h
    · obtain ⟨d,rfl⟩:∃ d,i= j+ d:=⟨i- j,by omega⟩
      rw [add_comm,Function.iterate_add_apply]; exact hM.2 d (by omega)
lemma Zdy {x:ℝ} {N j k:ℕ} (h:Zqh x N (j+ k)):Zqh x (syr^[j] N) k:=by
 refine ⟨?_,fun i hi=>?_⟩
 · rw [← Function.iterate_add_apply,add_comm]; exact h.1
 · rw [← Function.iterate_add_apply,add_comm]; exact h.2 _ (by omega)
def Zq3 (x:ℝ) (k:ℕ) (w:ℝ) (E:Set ℕ) (M:ℕ):Prop :=
 Odd M∧ Zqh x M k∧ syr^[k] M∈ E ∧ |Real.log M-(Real.log x+ k* c43)| ≤ w
structure GoodSetup (x lam:ℝ) (n₀ N:ℕ):Prop where
 odd:Odd N
 hl:0≤ lam
 good:Zsr lam n₀ N
 big:(2* n₀+ lam)* Real.log 2≤ Real.log N
 x0:0 < x
lemma GoodSetup.pos {x lam:ℝ} {n₀ N:ℕ} (h:GoodSetup x lam n₀ N):0 < N:=h.odd.pos
theorem Zlb {x lam w:ℝ} {n₀ N j k:ℕ} {E:Set ℕ} (hS:GoodSetup x lam n₀ N)
   (hk:1≤ k) (hjk:j+ k≤ n₀) (hw:2*(lam+1)+1≤ w)
   (hkw:w+2*(lam+1) < k* c43) :
   Zq3 x k w E (syr^[j] N)↔ Zqh x N (j+ k)∧ syr^[j+ k] N∈ E:=by
 have hx:=hS.x0
 have hN:=hS.pos
 have qm:∀ i≤ n₀,|Real.log (syr^[i] N)-(Real.log N- i* c43)| ≤ lam+1 :=
   fun i hi=>Zif hN hS.good hS.hl hS.big hi
 have hc:=Zqm
 have q4:=Zl3
 have qd:∀ i,(0:ℝ) < syr^[i] N:=fun i=>by
   exact_mod_cast (Zd5 N i hS.odd).pos
 constructor
 · rintro ⟨-,hM,hE,qav⟩
   have qcq:∀ i < j,x < syr^[i] N:=by
     intro i hi
     have h1:=abs_le.mp (qm i (by omega))
     have h2:=abs_le.mp (qm j (by omega))
     have h3:=abs_le.mp qav
     have hij:(i:ℝ)≤ j:=by exact_mod_cast hi.le
     have:Real.log x < Real.log (syr^[i] N):=by nlinarith
     exact (Real.log_lt_log_iff hx (qd i)).mp this
   refine ⟨Zg8 hM qcq,?_⟩
   rw [add_comm,Function.iterate_add_apply]; exact hE
 · rintro ⟨hF,hE⟩
   refine ⟨Zd5 N j hS.odd,Zdy hF,?_,?_⟩
   · rw [← Function.iterate_add_apply,add_comm]; exact hE
   · have hlo:Real.log (syr^[j+ k] N)≤ Real.log x:=Real.log_le_log (qd _) hF.1
     have hhi:Real.log x < Real.log (syr^[j+ k-1] N) :=
        Real.log_lt_log hx (hF.2 _ (by omega))
     have h1:=abs_le.mp (qm (j+ k) hjk)
     have h2:=abs_le.mp (qm (j+ k-1) (by omega))
     have h3:=abs_le.mp (qm j (by omega))
     have e:((j+ k-1:ℕ):ℝ)= j+ k-1:=by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
     rw [e] at h2
     push_cast at h1
     rw [abs_le]; constructor <;> nlinarith
theorem Zc4 {x lam:ℝ} {n₀ N:ℕ} (hS:GoodSetup x lam n₀ N) (hxN:x < N)
   (qph:Real.log N- n₀* c43+(lam+1)≤ Real.log x) :
   ∃ T,1≤ T∧ T≤ n₀∧ Zqh x N T ∧
     Real.log N- Real.log x-(lam+1)≤ T* c43 ∧
     (T:ℝ)* c43 < Real.log N- Real.log x+(lam+1)+ c43:=by
 classical
 have hx:=hS.x0
 have hN:=hS.pos
 have qm:∀ i≤ n₀,|Real.log (syr^[i] N)-(Real.log N- i* c43)| ≤ lam+1 :=
   fun i hi=>Zif hN hS.good hS.hl hS.big hi
 have qd:∀ i,(0:ℝ) < syr^[i] N:=fun i=>by
   exact_mod_cast (Zd5 N i hS.odd).pos
 have qo:∃ i,(syr^[i] N:ℝ)≤ x:=by
   refine ⟨n₀,?_⟩
   have h1:=abs_le.mp (qm n₀ le_rfl)
   have:Real.log (syr^[n₀] N)≤ Real.log x:=by linarith
   exact (Real.log_le_log_iff (qd _) hx).mp this
 set T:=Nat.find qo
 have hT1:(syr^[T] N:ℝ)≤ x:=Nat.find_spec qo
 have hT2:∀ i < T,x < syr^[i] N:=fun i hi=>lt_of_not_ge (Nat.find_min qo hi)
 have hTn:T≤ n₀:=Nat.find_min' qo (by
   have h1:=abs_le.mp (qm n₀ le_rfl)
   have:Real.log (syr^[n₀] N)≤ Real.log x:=by linarith
   exact (Real.log_le_log_iff (qd _) hx).mp this)
 have hT0:1≤ T:=by
   rcases Nat.eq_zero_or_pos T with h | h
   · rw [h] at hT1; simp at hT1; linarith
   · exact h
 refine ⟨T,hT0,hTn,⟨hT1,hT2⟩,?_,?_⟩
 · have h1:=abs_le.mp (qm T hTn)
   have:Real.log (syr^[T] N)≤ Real.log x:=Real.log_le_log (qd _) hT1
   linarith
 · have h1:=abs_le.mp (qm (T-1) (by omega))
   have:Real.log x < Real.log (syr^[T-1] N):=Real.log_lt_log hx (hT2 _ (by omega))
   have e:((T-1:ℕ):ℝ)= T-1:=by rw [Nat.cast_sub hT0]; push_cast; ring
   rw [e] at h1
   linarith
end TaoCollatz
end Tao_Sec5Det

section Tao_Sec5Mix
open Finset
namespace TaoCollatz
noncomputable def Zs6 (j:ℕ) (EF:Finset ℕ) (X:ZMod (3^ j)):ℝ :=
 3^ j*∑ M∈ EF.filter (fun M:ℕ=>((M:ℕ):ZMod (3^ j))= X),(1:ℝ)/ M
noncomputable def Zsl (j:ℕ) (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ):ℝ :=
 ∑ f∈ A,∑ M∈ EF,if (M:ZMod (3^ j))= Zne j (Zqr f) then
   (3:ℝ)^ j/((2:ℝ)^(Zqr f).sum* M- Znz (Zqr f)) else 0
noncomputable def Zso (k:ℕ) (EF:Finset ℕ):ℝ :=
 3^ k*∑ M∈ EF,(1:ℝ)/ M* Znm k (M:ZMod (3^ k))
lemma Zi3 (j:ℕ) (EF:Finset ℕ) (X:ZMod (3^ j)):0≤ Zs6 j EF X:=by
 unfold Zs6; exact mul_nonneg (by positivity) (sum_nonneg fun _ _=>by positivity)
lemma Zpz {j:ℕ} {EF:Finset ℕ} {xl xu:ℝ} (h3:(3:ℝ)^ j≤ xl) (hx:xl≤ xu)
   (hEF:∀ M∈ EF,xl≤ M∧(M:ℝ)≤ xu) (X:ZMod (3^ j)) :
   Zs6 j EF X≤ Real.log (xu/ xl)+2*3^ j/ xl:=by
  unfold Zs6
  have hq:((3^ j:ℕ):ℝ)≤ xl:=by push_cast; exact h3
  have q8:EF.filter (fun M:ℕ=>((M:ℕ):ZMod (3^ j))= X) ⊆
      (Icc ⌈xl⌉₊ ⌊xu⌋₊).filter (fun M=>M%3^ j= X.val):=by
   intro M hM
   obtain ⟨hM1,hM2⟩:=mem_filter.mp hM
   obtain ⟨h1,h2⟩:=hEF M hM1
   refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr h1,Nat.le_floor h2⟩,?_⟩
   rw [← hM2,ZMod.val_natCast]
  have h1:∑ M∈ EF.filter (fun M:ℕ=>((M:ℕ):ZMod (3^ j))= X),(1:ℝ)/ M ≤
      Zrp (3^ j) X.val xl xu :=
   sum_le_sum_of_subset_of_nonneg q8 fun _ _ _=>by positivity
  have h2:=Zib (3^ j) X.val (by positivity) (ZMod.val_lt X) hq hx
  have h3':(0:ℝ) < 3^ j:=by positivity
  calc (3:ℝ)^ j*∑ M∈ EF.filter (fun M:ℕ=>((M:ℕ):ZMod (3^ j))= X),(1:ℝ)/ M
      ≤ 3^ j*(Real.log (xu/ xl)/((3^ j:ℕ):ℝ)+2/ xl) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) h3'.le
   _= _:=by push_cast; field_simp
noncomputable def Zrz (j:ℕ) (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ):ℝ :=
 ∑ f∈ A,Zlq f* Zs6 j EF (Zne j (Zqr f))
lemma Zo8 (j:ℕ) (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ) :
  Zrz j A EF=∑ f∈ A,∑ M∈ EF,if (M:ZMod (3^ j))= Zne j (Zqr f) then
      Zlq f*(3^ j/ M) else 0:=by
 unfold Zrz Zs6
 refine sum_congr rfl fun f _=>?_
 rw [sum_filter,mul_sum,mul_sum]
 refine sum_congr rfl fun M _=>?_
 split_ifs <;> ring
lemma Zf4 {j:ℕ} {A:Finset (Fin j→ ℕ)} {EF:Finset ℕ} {xl:ℝ}
     (h3:2*(3:ℝ)^ j≤ xl) (hEF:∀ M∈ EF,xl≤ M) :
     |Zsl j A EF- Zrz j A EF| ≤ 2*3^ j/ xl* Zrz j A EF:=by
 rw [Zo8,Zsl,← sum_sub_distrib,mul_sum]
 refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _=>?_)
 rw [← sum_sub_distrib,mul_sum]
 refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun M hM=>?_)
 split_ifs with hc
 swap; · simp
 have qu:0 < xl:=lt_of_lt_of_le (by positivity) h3
 have hMx:=hEF M hM
 have qq:(0:ℝ) < M:=lt_of_lt_of_le qu hMx
 set s:=(Zqr f).sum
 have qbe:(Znz (Zqr f):ℝ)≤3^ j*2^ s:=by
     have:=Zhm (Zqr f); rw [Zfg] at this; exact_mod_cast this
 have hoff0:(0:ℝ)≤ Znz (Zqr f):=by positivity
 set a:ℝ:=2^ s* M
 set b:ℝ:=(Znz (Zqr f):ℝ)
 have ha:0 < a:=by positivity
 have hba:2* b≤ a:=by
     have:2*(3:ℝ)^ j*2^ s≤ M*2^ s:=mul_le_mul_of_nonneg_right (h3.trans hMx) (by positivity)
     simp only [a]; nlinarith
 have hg:Zlq f*(3^ j/ M)=3^ j/ a:=by
     simp only [Zlq,a,s,one_div,inv_pow]; field_simp
 rw [hg]
 have hab:0 < a- b:=by linarith
 have e:3^ j/(a- b)-3^ j/ a=3^ j* b/(a*(a- b)):=by field_simp; ring
 rw [e,abs_of_nonneg (by positivity)]
 rw [div_le_iff₀ (by positivity)]
 have hb':b≤3^ j*2^ s:=qbe
 have key:b* xl≤3^ j* a:=by
     have:b* xl≤3^ j*2^ s* M :=
      mul_le_mul hb' hMx qu.le (by positivity)
     simp only [a]; linarith
 have h2:a≤2*(a- b):=by linarith
 calc 3^ j* b=3^ j* b* xl/ xl:=by field_simp
     _≤3^ j*(3^ j* a)/ xl:=by
       apply div_le_div_of_nonneg_right _ qu.le
       rw [mul_assoc]; exact mul_le_mul_of_nonneg_left key (by positivity)
     _=2*3^ j/ xl*(3^ j/ a)*(a*(a/2)):=by field_simp
     _≤2*3^ j/ xl*(3^ j/ a)*(a*(a- b)):=by
       apply mul_le_mul_of_nonneg_left _ (by positivity)
       apply mul_le_mul_of_nonneg_left _ ha.le; linarith
open Classical in
lemma Zem (j:ℕ) (A:Finset (Fin j→ ℕ)) (X:ZMod (3^ j)) :
  Znm j X=∑ f∈ A,(if Zne j (Zqr f)= X then Zlq f else 0) +
      ∑' f:Fin j→ ℕ,if Zne j (Zqr f)= X∧ f∉ A then Zlq f else 0:=by
 unfold Znm
 have hpt:∀ f:Fin j→ ℕ,(if Zne j (Zqr f)= X then Zlq f else 0) =
      (if Zne j (Zqr f)= X∧ f∈ A then Zlq f else 0) +
      (if Zne j (Zqr f)= X∧ f∉ A then Zlq f else 0):=by
  intro f; by_cases h1:Zne j (Zqr f)= X <;> by_cases h2:f∈ A <;> simp [h1,h2]
 simp_rw [hpt]
 rw [Summable.tsum_add (Zcw _) (Zcw _)]
 congr 1
 rw [tsum_eq_sum (s:=A) (fun f hf=>by simp [hf])]
 refine sum_congr rfl fun f hf=>?_
 simp [hf]
open Classical in
lemma Zkt {j:ℕ} (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ) {cmax δ:ℝ}
    (hc:∀ X,Zs6 j EF X≤ cmax)
    (hδ:∑' f:Fin j→ ℕ,(if f∉ A then Zlq f else 0)≤ δ) :
    0 ≤ (∑ X, Zs6 j EF X * Znm j X) - Zrz j A EF ∧
      (∑ X,Zs6 j EF X* Znm j X)- Zrz j A EF≤ cmax* δ:=by
 have hV : Zrz j A EF = ∑ X, Zs6 j EF X *
      ∑ f∈ A,(if Zne j (Zqr f)= X then Zlq f else 0):=by
    unfold Zrz
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f _=>?_
    simp only [mul_ite,mul_zero]
    rw [sum_ite_eq]; simp [mul_comm]
 set T : ZMod (3 ^ j) → ℝ := fun X =>
    ∑' f:Fin j→ ℕ,if Zne j (Zqr f)= X∧ f∉ A then Zlq f else 0
 have qfg:(∑ X,Zs6 j EF X* Znm j X)- Zrz j A EF=∑ X,Zs6 j EF X* T X:=by
    rw [hV,← sum_sub_distrib]
    refine sum_congr rfl fun X _=>?_
    rw [Zem j A X]; ring
 have hT0:∀ X,0≤ T X:=fun X=>tsum_nonneg fun f=>Zep _ f
 have hTs : ∑ X, T X ≤ δ := by
    simp only [T]
    rw [← Summable.tsum_finsetSum (fun X _=>Zcw _)]
    refine le_trans (le_of_eq ?_) hδ
    congr 1; funext f
    by_cases hf:f∈ A
    · simp [hf]
    · simp only [hf,not_false_eq_true,and_true]
      rw [sum_ite_eq]; simp
 rw [qfg]
 constructor
 · exact sum_nonneg fun X _=>mul_nonneg (Zi3 j EF X) (hT0 X)
 · calc ∑ X, Zs6 j EF X * T X ≤ ∑ X, cmax * T X :=
          sum_le_sum fun X _=>mul_le_mul_of_nonneg_right (hc X) (hT0 X)
      _= cmax*∑ X,T X:=by rw [mul_sum]
      _ ≤ cmax* δ:=by
          have:0≤ cmax:=(Zi3 j EF 0).trans (hc 0)
          exact mul_le_mul_of_nonneg_left hTs this
lemma Zhn {k j:ℕ} (hkj:k≤ j) (EF:Finset ℕ) :
    ∑ X,Zs6 j EF X* Zsv k (Znm j) X= Zso k EF:=by
  classical
  unfold Zs6 Zsv Zso
  have qpz : ∀ M : ℕ, ∑ Y' ∈ (univ : Finset (ZMod (3 ^ j))).filter
      (fun Y'=>Y'.val%3^ k=(M:ZMod (3^ j)).val%3^ k),Znm j Y' =
      Znm k (M:ZMod (3^ k)):=by
    intro M
    rw [Zdu k j hkj]
    congr 1
    refine filter_congr fun Y' _=>?_
    rw [← Zfc hkj,map_natCast]
  have e : ∀ X : ZMod (3 ^ j), (3 : ℝ) ^ j * (∑ M ∈ EF.filter (fun M : ℕ => ((M : ℕ) : ZMod (3 ^ j)) = X),
      (1 : ℝ) / M) * ((3 : ℝ) ^ ((k : ℤ) - j) * ∑ Y' ∈ (univ : Finset (ZMod (3 ^ j))).filter
        (fun Y'=>Y'.val%3^ k= X.val%3^ k),Znm j Y') =
      (3 : ℝ) ^ k * ∑ M ∈ EF, if (M : ZMod (3 ^ j)) = X then (1 : ℝ) / M *
        ∑ Y'∈(univ:Finset (ZMod (3^ j))).filter
          (fun Y'=>Y'.val%3^ k=(M:ZMod (3^ j)).val%3^ k),Znm j Y' else 0:=by
    intro X
    have h3:(3:ℝ)^ j*(3:ℝ)^((k:ℤ)- j)=3^ k:=by
      rw [← zpow_natCast,← zpow_add₀ (by norm_num)]; simp
    have hR : (∑ M ∈ EF, if (M : ZMod (3 ^ j)) = X then (1 : ℝ) / M *
        ∑ Y'∈(univ:Finset (ZMod (3^ j))).filter
          (fun Y'=>Y'.val%3^ k=(M:ZMod (3^ j)).val%3^ k),Znm j Y' else 0) =
        (∑ M∈ EF,if (M:ZMod (3^ j))= X then (1:ℝ)/ M else 0) *
        ∑ Y'∈(univ:Finset (ZMod (3^ j))).filter
          (fun Y'=>Y'.val%3^ k= X.val%3^ k),Znm j Y':=by
      rw [sum_mul]
      refine sum_congr rfl fun M _=>?_
      split_ifs with h
      · rw [h]
      · simp
    rw [sum_filter,hR,← h3]; ring
  simp_rw [e]
  rw [← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun M _=>?_
  rw [sum_ite_eq]; simp only [mem_univ,if_true]
  rw [qpz]
theorem Zlt {k j : ℕ} (hkj : k ≤ j) (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ)
    {xl xu δ:ℝ} (h3:2*(3:ℝ)^ j≤ xl) (hx:xl≤ xu)
    (hEF:∀ M∈ EF,xl≤ M∧(M:ℝ)≤ xu)
    (hδ:∑' f:Fin j→ ℕ,(if f∉ A then Zlq f else 0)≤ δ) :
    |Zsl j A EF- Zso k EF| ≤
      (Real.log (xu/ xl)+1)*(2*3^ j/ xl+ δ+ Zs4 k (Znm j)):=by
  classical
  have qu:0 < xl:=lt_of_lt_of_le (by positivity) h3
  have h3' : (3 : ℝ) ^ j ≤ xl := by have:(0:ℝ)≤3^ j:=by positivity
                                    linarith
  have hε:2*3^ j/ xl≤1:=by rw [div_le_one qu]; exact h3
  set cmax:=Real.log (xu/ xl)+1
  have hc:∀ X,Zs6 j EF X≤ cmax:=fun X =>
    (Zpz h3' hx hEF X).trans (by simp only [cmax]; linarith)
  have hcm:0≤ cmax:=(Zi3 j EF 0).trans (hc 0)
  have hVm0:0≤ Zrz j A EF :=
    sum_nonneg fun f _=>mul_nonneg (Zcp f) (Zi3 _ _ _)
  have hVm : Zrz j A EF ≤ cmax := by
    calc Zrz j A EF≤∑ f∈ A,Zlq f* cmax :=
          sum_le_sum fun f _=>mul_le_mul_of_nonneg_left (hc _) (Zcp f)
      _=(∑ f∈ A,Zlq f)* cmax:=by rw [sum_mul]
      _≤1* cmax:=mul_le_mul_of_nonneg_right (Zdc A) hcm
      _= cmax:=one_mul _
  have h1:=Zf4 (A:=A) h3 (fun M hM=>(hEF M hM).1)
  obtain ⟨h2a,h2b⟩:=Zkt A EF hc hδ
  have h4 : |(∑ X,Zs6 j EF X* Znm j X)- Zso k EF| ≤ cmax* Zs4 k (Znm j):=by
    rw [← Zhn hkj EF,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold Zs4
    rw [mul_sum]
    refine sum_le_sum fun X _=>?_
    rw [← mul_sub,abs_mul,abs_of_nonneg (Zi3 j EF X)]
    exact mul_le_mul_of_nonneg_right (hc X) (abs_nonneg _)
  have h1' : |Zsl j A EF- Zrz j A EF| ≤ cmax*(2*3^ j/ xl) :=
    h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hVm (by positivity))
  calc |Zsl j A EF- Zso k EF|
      ≤ |Zsl j A EF- Zrz j A EF| +
        |(∑ X,Zs6 j EF X* Znm j X)- Zrz j A EF| +
        |(∑ X,Zs6 j EF X* Znm j X)- Zso k EF| := by
        have t1:=abs_sub_le (Zsl j A EF) (Zrz j A EF) (Zso k EF)
        have t2:=abs_sub_le (Zrz j A EF) (∑ X,Zs6 j EF X* Znm j X) (Zso k EF)
        have t3:=abs_sub_comm (Zrz j A EF) (∑ X,Zs6 j EF X* Znm j X)
        linarith
    _ ≤ cmax*(2*3^ j/ xl)+ cmax* δ+ cmax* Zs4 k (Znm j):=by
        rw [abs_of_nonneg h2a]; linarith
    _= _:=by ring
end TaoCollatz
end Tao_Sec5Mix

section Tao_Sec5Count
open Finset
namespace TaoCollatz
open Classical
noncomputable def Zs0 (lam:ℝ) (j K:ℕ):Finset (Fin j→ ℕ) :=
 (box j K).filter (fun f=>¬ Zrg lam j (Zqr f))
noncomputable def Zsz (x:ℝ) (k:ℕ) (w:ℝ) (E:Set ℕ):Finset ℕ :=
 (range (⌊Real.exp (Real.log x+ k* c43+ w)⌋₊+1)).filter (Zq3 x k w E)
lemma Zlx {lam:ℝ} {j:ℕ} {f:Fin j→ ℕ} (h:¬ Zrg lam j (Zqr f)) (i:Fin j) :
  (f i:ℝ)+1≤2+2* lam:=by
 unfold Zrg at h
 push_neg at h
 have hl:i.val < (Zqr f).length:=by rw [Zfg]; exact i.2
 have h1:=abs_le.mp (h i.val i.2.le)
 have h2:=abs_le.mp (h (i.val+1) i.2)
 rw [List.sum_take_succ _ _ hl] at h2
 have e:(Zqr f)[i.val]= f i+1:=by simp [Zqr]
 rw [e] at h2
 push_cast at h1 h2
 linarith
lemma Zae {j N:ℕ} (hN:Odd N) (f:Fin j→ ℕ) :
  Zqb j N= Zqr f↔ Zok j N= f:=by
 rw [← Zdo hN]
 exact ⟨fun h=>Zch h,fun h=>by rw [h]⟩
lemma Zid {lam:ℝ} {j K N:ℕ} (hN:Odd N) (hK:2* lam+2 < K) :
  Zok j N∈ Zs0 lam j K↔ Zsr lam j N:=by
 rw [Zbg,← Zdo hN]
 unfold Zs0
 rw [mem_filter]
 refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
 unfold box
 rw [Fintype.mem_piFinset]
 intro i
 rw [mem_range]
 have:=Zlx h i
 have:(Zok j N i:ℝ) < K:=by linarith
 exact_mod_cast this
lemma Zhi {x w:ℝ} {k:ℕ} {E:Set ℕ} (M:ℕ) :
  M∈ Zsz x k w E↔ Zq3 x k w E M:=by
 unfold Zsz
 rw [mem_filter]
 refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
 rw [mem_range,Nat.lt_add_one_iff]
 apply Nat.le_floor
 have hM:(0:ℝ) < M:=by exact_mod_cast h.1.pos
 have:=(abs_le.mp h.2.2.2).2
 rw [← Real.exp_log hM]
 exact Real.exp_le_exp.mpr (by linarith)
lemma Zkj {lam x w:ℝ} {j k K N:ℕ} {E:Set ℕ} (hN:Odd N) (hK:2* lam+2 < K) :
    (if Zq3 x k w E (syr^[j] N)∧ Zsr lam j N then (1:ℝ)/ N else 0) =
      ∑ f∈ Zs0 lam j K,∑ M∈ Zsz x k w E,
        if Zqb j N= Zqr f∧ syr^[j] N= M then (1:ℝ)/ N else 0:=by
  simp only [ite_and]
  simp_rw [Zae hN]
  rw [sum_comm]
  simp only [sum_ite_eq]
  by_cases hA:Zok j N∈ Zs0 lam j K
  · simp only [hA,if_true,sum_ite_eq,Zhi]
    rw [Zid hN hK] at hA; simp [hA]
  · simp only [hA,if_false,sum_const_zero]
    rw [Zid hN hK] at hA; simp [hA]
lemma Zet {j:ℕ} (l:List ℕ) (M:ℕ) (qh:Znz l≤2^ l.sum* M) :
   (M:ZMod (3^ j))= Zne j l↔∃ N,2^ l.sum* M=3^ j* N+ Znz l:=by
 have hu:=(Zls j).pow l.sum
 constructor
 · intro h
   have h1:((2^ l.sum* M:ℕ):ZMod (3^ j))=(Znz l:ZMod (3^ j)):=by
      push_cast; rw [h,mul_comm,Zfe]
   rw [ZMod.natCast_eq_natCast_iff'] at h1
   have h2:3^ j∣2^ l.sum* M- Znz l :=
      (Nat.modEq_iff_dvd' qh).mp h1.symm
   obtain ⟨N,hN⟩:=h2
   exact ⟨N,by omega⟩
 · rintro ⟨N,hN⟩
   rw [← hu.mul_left_inj,Zfe]
   have:=congrArg (fun z:ℕ=>(z:ZMod (3^ j))) hN
   simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at this
   rw [show ((3:ZMod (3^ j))^ j)=0 by exact_mod_cast ZMod.natCast_self (3^ j),
      zero_mul,zero_add] at this
   rw [← this]; ring
lemma Zkg {lam x y w:ℝ} {j k K:ℕ} {E:Set ℕ} (hj:1≤ j) (hx:0 < x) (hy:0 < y)
    (hl:0≤ lam) {f:Fin j→ ℕ} (hf:f∈ Zs0 lam j K) {M:ℕ} (hM:M∈ Zsz x k w E)
    (hM3:Real.log 2+ j* Real.log 3≤ Real.log x+ k* c43- w)
    (hlo:Real.log y≤ Real.log x+(j+ k)* c43-(lam+ w+1))
    (hhi:Real.log x+(j+ k)* c43+ lam+ w≤ Zr9* Real.log y) :
    ∑ N ∈ Zjk y, (if Zqb j N = Zqr f ∧ syr^[j] N = M then (1 : ℝ) / N else 0) =
      if (M : ZMod (3 ^ j)) = Zne j (Zqr f) then
        (3:ℝ)^ j/((2:ℝ)^(Zqr f).sum* M- Znz (Zqr f)) else 0:=by
  have hEp:=(Zhi M).mp hM
  have hMo:Odd M:=hEp.1
  have qq:(0:ℝ) < M:=by exact_mod_cast hMo.pos
  have qav:=abs_le.mp hEp.2.2.2
  have hfd:¬ Zrg lam j (Zqr f):=(mem_filter.mp hf).2
  set l:=Zqr f
  set s:=l.sum
  have q2:l.length= j:=Zfg f
  have qd:∀ a∈ l,1≤ a:=Zke f
  have hM3' : 2 * (3 : ℝ) ^ j ≤ M := by
    have:Real.log (2*(3:ℝ)^ j)≤ Real.log M:=by
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; linarith
    exact (Real.log_le_log_iff (by positivity) qq).mp this
  have qbe:(Znz l:ℝ)≤3^ j*2^ s:=by
    have:=Zhm l; rw [q2] at this; exact_mod_cast this
  have qh : Znz l ≤ 2 ^ s * M := by
    have : (Znz l : ℝ) ≤ 2 ^ s * M := by
      have:(3:ℝ)^ j*2^ s≤ M*2^ s :=
        mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ)≤3^ j by positivity]) (by positivity)
      linarith
    exact_mod_cast this
  have hpt : ∀ N ∈ Zjk y, (Zqb j N = l ∧ syr^[j] N = M) ↔
      2^ s* M=3^ j* N+ Znz l:=by
    intro N _
    constructor
    · rintro ⟨h1,h2⟩
      have:=Zfh j N; rw [h1,h2] at this; exact this
    · intro h
      obtain ⟨h1,h2⟩:=Ze9 j N M l q2 qd hMo h
      exact ⟨h1.symm,h2.symm⟩
  rw [sum_congr rfl fun N hN=>by rw [if_congr (hpt N hN) rfl rfl]]
  split_ifs with hc
  · obtain ⟨N₀,hN₀⟩:=(Zet l M qh).mp hc
    have qb5 : ∀ N, 2 ^ s * M = 3 ^ j * N + Znz l ↔ N₀ = N := by
      intro N; constructor
      · intro h; rw [hN₀] at h
        exact (Nat.eq_of_mul_eq_mul_left (by positivity) (by omega:3^ j* N₀=3^ j* N))
      · rintro rfl; exact hN₀
    simp_rw [qb5]
    rw [sum_ite_eq]
    have qgt:(3:ℝ)^ j* N₀=2^ s* M- Znz l:=by
      have:=congrArg (fun z:ℕ=>(z:ℝ)) hN₀; push_cast at this; linarith
    have qak : N₀ ∈ Zjk y := by
      have qa3 : Odd N₀ := by
        have qs:l≠[]:=by
          intro h; rw [h] at q2; simp at q2; omega
        have ho:=Zg4 qs qd
        have hs1:=Zcm qs qd
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        have h1:Even (2^ s* M):=by
          rw [Nat.even_mul]; left; exact (Nat.even_pow.mpr ⟨even_two,by omega⟩)
        rw [hN₀] at h1
        have h2:Even (3^ j* N₀):=by rw [Nat.even_mul]; right; exact hev
        have:=(Nat.even_add.mp h1).mp h2
        exact (Nat.not_even_iff_odd.mpr ho) this
      have qgb:(0:ℝ) < N₀:=by exact_mod_cast qa3.pos
      have qlw:=abs_le.mp (show |((s:ℕ):ℝ)-2* j| ≤ lam by
        unfold Zrg at hfd; push_neg at hfd
        have:=hfd j le_rfl
        rwa [List.take_of_length_le (by rw [q2])] at this)
      have hl2:=Real.log_two_lt_d9
      have qco:0 < Real.log 2:=Real.log_pos one_lt_two
      have qpm:=Zrm
      have hup:(3:ℝ)^ j* N₀≤2^ s* M:=by
        rw [qgt]; linarith [show (0:ℝ)≤ Znz l by positivity]
      have hdn : (2 : ℝ) ^ s * M ≤ 2 * ((3 : ℝ) ^ j * N₀) := by
        rw [qgt]
        have:(3:ℝ)^ j*2^ s*2≤ M*2^ s :=
          by nlinarith [show (0:ℝ) < 2^ s by positivity]
        linarith
      have L1:=Real.log_le_log (by positivity) hup
      have L2:=Real.log_le_log (by positivity) hdn
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow,Real.log_pow] at L1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at L2
      have qoo : |((s:ℕ):ℝ)* Real.log 2- j* Real.log 3- j* c43| ≤ lam:=by
        rw [qpm]
        have e : ((s : ℕ) : ℝ) * Real.log 2 - j * Real.log 3 - j * (2 * Real.log 2 - Real.log 3) =
            (((s:ℕ):ℝ)-2* j)* Real.log 2:=by ring
        rw [e,abs_mul,abs_of_pos qco]
        have : |((s:ℕ):ℝ)-2* j| ≤ lam:=abs_le.mpr qlw
        nlinarith [abs_nonneg (((s:ℕ):ℝ)-2* j)]
      have hdev':=abs_le.mp qoo
      have qhd:Real.log y≤ Real.log N₀:=by push_cast at *; nlinarith
      have qg7:Real.log N₀≤ Real.log (y^ Zr9):=by
        rw [Real.log_rpow hy]; push_cast at *; nlinarith
      unfold Zjk
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,qa3⟩
      · exact Nat.ceil_le.mpr ((Real.log_le_log_iff hy qgb).mp qhd)
      · exact Nat.le_floor ((Real.log_le_log_iff qgb (by positivity)).mp qg7)
    rw [if_pos qak,← qgt]
    have:(0:ℝ) < 3^ j:=by positivity
    field_simp
  · refine sum_eq_zero fun N _=>?_
    rw [if_neg]
    intro h
    exact hc ((Zet l M qh).mpr ⟨N,h⟩)
theorem Zpi {lam x y w:ℝ} {j k K:ℕ} {E:Set ℕ} (hj:1≤ j) (hx:0 < x) (hy:0 < y)
  (hl:0≤ lam) (hK:2* lam+2 < K)
  (hM3:Real.log 2+ j* Real.log 3≤ Real.log x+ k* c43- w)
  (hlo:Real.log y≤ Real.log x+(j+ k)* c43-(lam+ w+1))
  (hhi:Real.log x+(j+ k)* c43+ lam+ w≤ Zr9* Real.log y) :
  ∑ N∈ Zjk y,(if Zq3 x k w E (syr^[j] N)∧ Zsr lam j N then (1:ℝ)/ N else 0) =
    Zsl j (Zs0 lam j K) (Zsz x k w E):=by
 rw [sum_congr rfl fun N hN=>Zkj (Zd1 y N hN) hK]
 rw [sum_comm]
 refine sum_congr rfl fun f hf=>?_
 rw [sum_comm]
 refine sum_congr rfl fun M hM=>?_
 exact Zkg hj hx hy hl hf hM hM3 hlo hhi
end TaoCollatz
end Tao_Sec5Count

section Tao_Sec5Decomp
open Finset
namespace TaoCollatz
open Classical
theorem Zqt {lam x y w a b:ℝ} {n₀ k K:ℕ} {E:Set ℕ}
    (hx:0 < x) (hy:0 < y) (hl:0≤ lam) (hk:1≤ k) (hK:2* lam+2 < K)
    (hw:2*(lam+1)+1≤ w) (hkw:w+2*(lam+1) < k* c43)
    (hT:∀ t∈ Icc ⌈a⌉₊ ⌊b⌋₊,2* k≤ t∧ t≤ n₀)
    (ha:Real.log y- Real.log x+(lam+ w+1)≤ a* c43)
    (hb:b* c43≤ Zr9* Real.log y- Real.log x-(lam+ w))
    (hM3:Real.log 2+ n₀* Real.log 3≤ Real.log x+ k* c43- w)
    (q7:(2* n₀+ lam)* Real.log 2≤ Real.log y) (hxy:x < y)
    (qph:Zr9* Real.log y- n₀* c43+(lam+1)≤ Real.log x) :
    |∑ N∈ Zjk y,(if Zs8 x N∈ E then (1:ℝ)/ N else 0) -
        ∑ t∈ Icc ⌈a⌉₊ ⌊b⌋₊,Zsl (t- k) (Zs0 lam (t- k) K) (Zsz x k w E)| ≤
      (n₀+2)*∑ N∈ Zjk y,(if ¬ Zsr lam n₀ N then (1:ℝ)/ N else 0) +
      ∑ N∈ Zjk y,(if Real.log N < a* c43+ Real.log x+(lam+1) ∨
        b* c43+ Real.log x-(lam+2) < Real.log N then (1:ℝ)/ N else 0):=by
  set Ts:=Icc ⌈a⌉₊ ⌊b⌋₊
  have hc:=Zqm
  have q4:=Zl3
  have hlog3:0 < Real.log 3:=Real.log_pos (by norm_num)
  have hV:∀ t∈ Ts,Zsl (t- k) (Zs0 lam (t- k) K) (Zsz x k w E) =
      ∑ N∈ Zjk y,(if Zq3 x k w E (syr^[t- k] N)∧ Zsr lam (t- k) N then
        (1:ℝ)/ N else 0):=by
    intro t ht
    obtain ⟨h2k,htn⟩:=hT t ht
    obtain ⟨hta,htb⟩:=mem_Icc.mp ht
    have hta':a≤ t:=Nat.ceil_le.mp hta
    have htb':(t:ℝ)≤ b:=by
      have h0:0≤ b:=by
        have:(0:ℝ)≤ t:=by positivity
        by_contra hneg; push_neg at hneg
        have:⌊b⌋₊=0:=Nat.floor_eq_zero.mpr (by linarith)
        have:t=0:=by omega
        omega
      exact (Nat.le_floor_iff h0).mp htb
    have ecast:(((t- k:ℕ):ℝ)+ k)= t:=by rw [Nat.cast_sub (by omega)]; ring
    refine (Zpi (by omega) hx hy hl hK ?_ ?_ ?_).symm
    · have:((t- k:ℕ):ℝ)≤ n₀:=by exact_mod_cast (by omega:t- k≤ n₀)
      nlinarith
    · rw [ecast]; nlinarith
    · rw [ecast]; nlinarith
  rw [sum_congr rfl hV,sum_comm,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun N hN=>?_)
  have hNo:Odd N:=Zd1 y N hN
  have hN0:(0:ℝ) < N:=by exact_mod_cast hNo.pos
  have hNI:=mem_Icc.mp (mem_filter.mp hN).1
  have hyN:y≤ N:=Nat.ceil_le.mp hNI.1
  have hNy:(N:ℝ)≤ y^ Zr9:=(Nat.le_floor_iff (by positivity)).mp hNI.2
  have qod:Real.log y≤ Real.log N:=Real.log_le_log hy hyN
  have hlN2:Real.log N≤ Zr9* Real.log y:=by
    rw [← Real.log_rpow hy]; exact Real.log_le_log hN0 hNy
  have Zst:(0:ℝ)≤1/ N:=by positivity
  by_cases hg:Zsr lam n₀ N
  · have hS:GoodSetup x lam n₀ N:=⟨hNo,hl,hg,q7.trans qod,hx⟩
    obtain ⟨T,hT1,hTn,hF,hlo',hhi'⟩:=Zc4 hS (lt_of_lt_of_le hxy hyN)
      (by linarith)
    have qg:∑ t∈ Ts,(if Zq3 x k w E (syr^[t- k] N)∧ Zsr lam (t- k) N then
        (1:ℝ)/ N else 0)= if T∈ Ts∧ syr^[T] N∈ E then (1:ℝ)/ N else 0:=by
      rw [ite_and,← sum_ite_eq Ts T (fun _=>if syr^[T] N∈ E then (1:ℝ)/ N else 0)]
      refine sum_congr rfl fun t ht=>?_
      obtain ⟨h2k,htn⟩:=hT t ht
      have hjk:t- k+ k= t:=by omega
      have qb5:=Zlb (E:=E) (j:=t- k) hS hk (by omega) hw hkw
      rw [hjk] at qb5
      have qlo:Zsr lam (t- k) N:=hg.mono (by omega)
      by_cases htT:T= t
      · subst htT; simp [qb5,qlo,hF]
      · have:¬ Zqh x N t:=fun h=>htT (hF.unique h)
        simp [qb5,this,htT]
    rw [qg,if_neg (not_not.mpr hg),mul_zero,zero_add]
    have ql4:Zs8 x N= syr^[T] N:=hF.pass.2
    rw [ql4]
    by_cases qc6:Real.log N < a* c43+ Real.log x+(lam+1) ∨
        b* c43+ Real.log x-(lam+2) < Real.log N
    · rw [if_pos qc6]
      split_ifs <;> simp [abs_of_nonneg Zst]
    · push_neg at qc6
      have hTs:T∈ Ts:=by
        refine mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_,Nat.le_floor ?_⟩
        · have:a* c43≤ T* c43:=by linarith
          exact le_of_mul_le_mul_right this hc
        · have:(T:ℝ)* c43≤ b* c43:=by linarith
          exact le_of_mul_le_mul_right this hc
      have qs:¬ (Real.log N < a* c43+ Real.log x+(lam+1) ∨
          b* c43+ Real.log x-(lam+2) < Real.log N):=by
        rintro (h | h) <;> linarith [qc6.1,qc6.2]
      rw [if_neg qs]
      simp [hTs]
  · rw [if_pos hg]
    have qbq:(Ts.card:ℝ)≤ n₀+1:=by
      have:Ts⊆ range (n₀+1):=fun t ht=>mem_range.mpr (by have:=(hT t ht).2; omega)
      have:=card_le_card this
      rw [card_range] at this
      exact_mod_cast this
    have h1 : |(if Zs8 x N∈ E then (1:ℝ)/ N else 0)| ≤ 1/ N:=by
      split_ifs <;> simp [abs_of_nonneg Zst]
    have h2 : |∑ t∈ Ts,(if Zq3 x k w E (syr^[t- k] N)∧ Zsr lam (t- k) N then
        (1:ℝ)/ N else 0)| ≤ (n₀+1)*(1/ N):=by
      rw [abs_of_nonneg (sum_nonneg fun _ _=>by split_ifs <;> positivity)]
      calc _≤∑ t∈ Ts,(1:ℝ)/ N:=sum_le_sum fun _ _=>by split_ifs <;> simp [Zst]
        _= Ts.card*(1/ N):=by rw [sum_const,nsmul_eq_mul]
        _≤ _:=mul_le_mul_of_nonneg_right qbq Zst
    have h3:(0:ℝ)≤ if Real.log N < a* c43+ Real.log x+(lam+1) ∨
        b* c43+ Real.log x-(lam+2) < Real.log N then (1:ℝ)/ N else 0:=by
      split_ifs <;> positivity
    calc _ ≤ |(if Zs8 x N∈ E then (1:ℝ)/ N else 0)| + |∑ t∈ Ts,(if Zq3 x k w E
          (syr^[t- k] N)∧ Zsr lam (t- k) N then (1:ℝ)/ N else 0)| := abs_sub _ _
      _≤1/ N+(n₀+1)*(1/ N):=add_le_add h1 h2
      _≤ _:=by nlinarith
end TaoCollatz
end Tao_Sec5Decomp

section Tao_Sec5
open Finset Filter Topology
namespace TaoCollatz
lemma Zh3:Real.log 3 < 1.2:=by
 rw [Real.log_lt_iff_lt_exp (by norm_num)]
 have h1:=Real.exp_one_gt_d9
 have h2:(1.2:ℝ)≤ Real.exp 0.2:=by linarith [Real.add_one_le_exp (0.2:ℝ)]
 have:Real.exp 1.2= Real.exp 1* Real.exp 0.2:=by rw [← Real.exp_add]; norm_num
 rw [this]; nlinarith [Real.exp_pos 1]
lemma Zrk:(1:ℝ)/4≤ c43:=by
 have:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num)
 unfold c43; norm_num at this ⊢; linarith
lemma Zsi {s:ℝ} (hs:10^6≤ s) :
  0 < s∧10^6* s≤ s^2∧10^6* s^2≤ s^3∧10^6* s^3≤ s^4:=by
 have h0:0 < s:=by linarith
 refine ⟨h0,?_,?_,?_⟩
 · nlinarith
 · nlinarith [mul_le_mul_of_nonneg_left hs (pow_nonneg h0.le 2)]
 · nlinarith [mul_le_mul_of_nonneg_left hs (pow_nonneg h0.le 3)]
noncomputable def n0f (s:ℝ):ℕ:=⌊s^4/10⌋₊
noncomputable def kf (s:ℝ):ℕ:=⌊s^4/10^4⌋₊
noncomputable def Kf (s:ℝ):ℕ:=⌊2* s^3⌋₊+3
lemma Zlg (s:ℝ):((n0f s:ℕ):ℝ)≤ s^4/10∧ s^4/10-1 < n0f s :=
 ⟨Nat.floor_le (by positivity),by have:=Nat.lt_floor_add_one (s^4/10); unfold n0f; linarith⟩
lemma Zmq (s:ℝ):((kf s:ℕ):ℝ)≤ s^4/10^4∧ s^4/10^4-1 < kf s :=
 ⟨Nat.floor_le (by positivity),by have:=Nat.lt_floor_add_one (s^4/10^4); unfold kf; linarith⟩
lemma Zr2 (s:ℝ):2* s^3+2 < (Kf s:ℝ):=by
 have:=Nat.lt_floor_add_one (2* s^3)
 unfold Kf; push_cast; linarith
lemma Zac {lam:ℝ} {j K:ℕ} (hK:2* lam+2 < K) {f:Fin j→ ℕ}
  (h:f∉ Zs0 lam j K):Zrg lam j (Zqr f):=by
 classical
 by_contra hd
 apply h
 unfold Zs0
 rw [mem_filter]
 refine ⟨?_,hd⟩
 unfold box
 rw [Fintype.mem_piFinset]
 intro i
 rw [mem_range]
 have:=Zlx hd i
 exact_mod_cast (by linarith:(f i:ℝ) < K)
lemma Zkk (k:ℕ) (EF:Finset ℕ):0≤ Zso k EF:=by
 unfold Zso
 exact mul_nonneg (by positivity)
  (sum_nonneg fun M _=>mul_nonneg (by positivity) (Zdq _ _))
lemma Zka {P1 P2 Z ρ1 ρ2 e1 e2 η c:ℝ} (hc:0 < c) (hP1:P1≤1) (hZ:0≤ Z)
  (h1:P1= ρ1* Z+ e1) (h2:P2= ρ2* Z+ e2) (hr1 : |ρ1* c-1| ≤ η)
  (hr2 : |ρ2* c-1| ≤ η) (hη:η≤1/2) :
  |P1- P2| ≤ 4* η*(1 + |e1|) + |e1| + |e2| := by
 have hr1':=abs_le.mp hr1
 have hr2':=abs_le.mp hr2
 have he1:=le_abs_self e1
 have qpb:=neg_abs_le e1
 have hZc:Z≤2* c*(1 + |e1|):=by
  have hρ:1/2≤ ρ1* c:=by linarith
  have:ρ1* c* Z≤ c*(1 + |e1|):=by nlinarith
  nlinarith
 have qfg : |(ρ1- ρ2)* Z| ≤ 2* η/ c* Z:=by
  rw [abs_mul,abs_of_nonneg hZ]
  apply mul_le_mul_of_nonneg_right _ hZ
  rw [le_div_iff₀ hc]
  have e : |ρ1- ρ2| * c = |(ρ1- ρ2)* c| := by rw [abs_mul,abs_of_pos hc]
  rw [e,abs_le]; constructor <;> nlinarith
 have hη0:0≤ η:=le_trans (abs_nonneg _) hr1
 have:2* η/ c* Z≤4* η*(1 + |e1|):=by
  rw [div_mul_eq_mul_div,div_le_iff₀ hc]; nlinarith
 have e:P1- P2=(ρ1- ρ2)* Z+(e1- e2):=by rw [h1,h2]; ring
 rw [e]
 calc |(ρ1- ρ2)* Z+(e1- e2)| ≤ |(ρ1- ρ2)* Z| + |e1- e2| := abs_add_le _ _
  _≤ _:=by linarith [abs_sub e1 e2]
lemma Zab {y:ℝ} (hy:0 < y) {N:ℕ} (hN:N∈ Zjk y) :
  y≤ N∧(N:ℝ)≤ y^ Zr9:=by
 have hNI:=mem_Icc.mp (mem_filter.mp hN).1
 exact ⟨Nat.ceil_le.mp hNI.1,(Nat.le_floor_iff (by positivity)).mp hNI.2⟩
lemma Zcl {y A B:ℝ} (P:ℕ→ Prop) [DecidablePred P]
   (h:∀ N∈ Zjk y,P N→ A≤ N∧(N:ℝ)≤ B) :
   ∑ N∈ Zjk y,(if P N then (1:ℝ)/ N else 0)≤ Zrp 2 1 A B:=by
 rw [← sum_filter]
 unfold Zrp
 apply sum_le_sum_of_subset_of_nonneg
 · intro N hN
   obtain ⟨hN1,hN2⟩:=mem_filter.mp hN
   obtain ⟨h1,h2⟩:=h N hN1 hN2
   exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr h1,Nat.le_floor h2⟩,
      Nat.odd_iff.mp (Zd1 y N hN1)⟩
 · intro _ _ _; positivity
set_option maxHeartbeats 4000000 in
open Classical in
theorem Zgf {s x y β : ℝ} (hs : 10 ^ 6 ≤ s) (hx : 0 < x) (hL : Real.log x = s ^ 4)
    (hy:0 < y) (hly:Real.log y= β* Real.log x) (hβ1:Zr9≤ β) (hβ2:β≤ Zr9^2)
    (hB:((n0f s:ℝ)+2)* Zqc (Zjk y) (fun N=>¬ Zsr (s^3) (n0f s) N)≤1/ s)
    (hδ : ∀ j, 1 ≤ j → j ≤ n0f s → (4 * s ^ 3 + 7) *
      ∑' f:Fin j→ ℕ,(if Zrg (s^3) j (Zqr f) then Zlq f else 0)≤1/ s)
    (hO:∀ j,kf s≤ j→ j≤ n0f s→(4* s^3+7)* Zs4 (kf s) (Znm j)≤1/ s)
    (E:Set ℕ) :
    ∃ ρ e : ℝ, Zqc (Zjk y) (fun N => Zs8 x N ∈ E) =
        ρ* Zso (kf s) (Zsz x (kf s) (2* s^3+3) E)+ e ∧
      |e| ≤ 13000/ s ∧ |ρ*(c43/2)-1| ≤ 10^4/ s:=by
  obtain ⟨qn,hs2,hs3,hs4⟩:=Zsi hs
  have hs5:10^6* s^4≤ s^5:=by
    nlinarith [mul_le_mul_of_nonneg_left hs (pow_nonneg qn.le 4)]
  set n₀:=n0f s with hn₀
  set k:=kf s with hk
  set K:=Kf s with qc8
  obtain ⟨qb4,qdn⟩:=Zlg s
  obtain ⟨hku,hkl⟩:=Zmq s
  have hKl:=Zr2 s
  have q4:=Zl3
  have hc4:=Zrk
  have qt:=Zqm
  have hl3:=Zh3
  have qg2:0 < Real.log 3:=Real.log_pos (by norm_num)
  have hl2:=Real.log_two_lt_d9
  have qco:=Real.log_two_gt_d9
  have hα:Zr9=1.001:=rfl
  set ly:=Real.log y with hlydef
  rw [hL] at hly
  have hb1:(1.001:ℝ)≤ β:=hβ1
  have hb2:β≤1.002001:=by rw [hα] at hβ2; norm_num at hβ2; linarith
  have qdr:1.001* s^4≤ ly:=by rw [hly]; exact mul_le_mul_of_nonneg_right hb1 (by positivity)
  have qdi:ly≤1.002001* s^4:=by rw [hly]; exact mul_le_mul_of_nonneg_right hb2 (by positivity)
  have hk1:1≤ k:=by
    have:(0:ℝ) < k:=by linarith
    exact_mod_cast this
  have hn0c : (s ^ 4 / 10 - 1) / 4 ≤ n₀ * c43 := by
    calc (s^4/10-1)/4≤ n₀*(1/4):=by linarith
      _≤ n₀* c43:=mul_le_mul_of_nonneg_left hc4 (by positivity)
  have hkc : (s ^ 4 / 10 ^ 4 - 1) / 4 ≤ k * c43 := by
    calc (s^4/10^4-1)/4≤ k*(1/4):=by linarith
      _≤ k* c43:=mul_le_mul_of_nonneg_left hc4 (by positivity)
  have qpo:(n₀:ℝ)* Real.log 3≤ s^4/10*1.2 :=
    mul_le_mul qb4 hl3.le qg2.le (by positivity)
  set a:ℝ:=(ly- s^4+(s^3+(2* s^3+3)+1))/ c43 with ha
  set b:ℝ:=(Zr9* ly- s^4-(s^3+(2* s^3+3)))/ c43 with hb
  have hac:a* c43= ly- s^4+(s^3+(2* s^3+3)+1):=div_mul_cancel₀ _ qt.ne'
  have hbc:b* c43= Zr9* ly- s^4-(s^3+(2* s^3+3)):=div_mul_cancel₀ _ qt.ne'
  rw [hα] at hbc
  have ha0:0≤ a:=div_nonneg (by linarith) qt.le
  have hb0:0≤ b:=by
    have:0≤ b* c43:=by rw [hbc]; linarith
    exact nonneg_of_mul_nonneg_left this qt
  have hale:a* c43≤ a:=mul_le_of_le_one_right ha0 q4.le
  have hble:b≤4*(b* c43):=by
    have:=mul_le_mul_of_nonneg_left hc4 hb0; linarith
  set Ts:=Icc ⌈a⌉₊ ⌊b⌋₊ with hTs
  have hT : ∀ t ∈ Ts, 2 * k ≤ t ∧ t ≤ n₀ := by
    intro t ht
    obtain ⟨h1,h2⟩:=mem_Icc.mp ht
    have h1':a≤ t:=Nat.ceil_le.mp h1
    have h2':(t:ℝ)≤ b:=le_trans (by exact_mod_cast h2) (Nat.floor_le hb0)
    constructor
    · have:((2* k:ℕ):ℝ)≤ t:=by push_cast; linarith
      exact_mod_cast this
    · have:(t:ℝ)≤ n₀:=by linarith
      exact_mod_cast this
  have hxy:x < y:=by
    rw [← Real.log_lt_log_iff hx hy,hL]; linarith
  have q7 : (2 * n₀ + s ^ 3) * Real.log 2 ≤ ly := by
    have:(2* n₀+ s^3)* Real.log 2≤(2*(s^4/10)+ s^3)*0.6931471808 :=
      mul_le_mul (by linarith) hl2.le (Real.log_pos one_lt_two).le (by positivity)
    linarith
  have hD:=Zqt (lam:=s^3) (w:=2* s^3+3) (n₀:=n₀) (k:=k) (K:=K) (E:=E)
    (a:=a) (b:=b) hx hy (by positivity) hk1 (by linarith) (by linarith) (by linarith)
    hT (by rw [hL]; linarith) (by rw [hL,hα]; linarith) (by rw [hL]; linarith) q7 hxy
    (by rw [hL,hα]; linarith)
  obtain ⟨Z,hZ⟩:∃ Z,Z= Zso k (Zsz x k (2* s^3+3) E):=⟨_,rfl⟩
  have hV : ∀ t ∈ Ts, |Zsl (t - k) (Zs0 (s ^ 3) (t - k) K) (Zsz x k (2 * s ^ 3 + 3) E) - Z|
      ≤ 3/ s:=by
    intro t ht
    obtain ⟨h2k,htn⟩:=hT t ht
    have hkj:k≤ t- k:=by omega
    have hj1:1≤ t- k:=by omega
    have hjn:t- k≤ n₀:=by omega
    set j:=t- k with hj
    set xl:=Real.exp (s^4+ k* c43-(2* s^3+3)) with hxl
    set xu:=Real.exp (s^4+ k* c43+(2* s^3+3)) with hxu
    have qox:0 < xl:=Real.exp_pos _
    have h3j : (3 : ℝ) ^ j * s ^ 5 ≤ xl := by
      have e1:(3:ℝ)^ j= Real.exp (j* Real.log 3):=by
        rw [← Real.log_pow,Real.exp_log (by positivity)]
      have e2 : s ^ 5 ≤ Real.exp (5 * s) := by
        have:s≤ Real.exp s:=by linarith [Real.add_one_le_exp s]
        calc s^5≤(Real.exp s)^5:=pow_le_pow_left₀ qn.le this 5
          _= Real.exp (5* s):=by rw [← Real.exp_nat_mul]; norm_num
      have hj3:(j:ℝ)* Real.log 3≤ s^4/10*1.2 :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) qg2.le) qpo
      rw [e1]
      calc Real.exp (j* Real.log 3)* s^5≤ Real.exp (j* Real.log 3)* Real.exp (5* s) :=
            mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
        _= Real.exp (j* Real.log 3+5* s):=by rw [Real.exp_add]
        _≤ xl:=Real.exp_le_exp.mpr (by linarith)
    have qit:(0:ℝ) < 3^ j:=by positivity
    have ql9:(4* s^3+7)*2* s≤ s^5:=by
      have:(4* s^3+7)*2* s=8* s^4+14* s:=by ring
      rw [this]; linarith
    have h3':2*(3:ℝ)^ j≤ xl:=by
      have:=mul_le_mul_of_nonneg_left (show (2:ℝ)≤ s^5 by linarith) qit.le; linarith
    have hEF:∀ M∈ Zsz x k (2* s^3+3) E,xl≤ M∧(M:ℝ)≤ xu:=by
      intro M hM
      have hE:=(Zhi M).mp hM
      have qq:(0:ℝ) < M:=by exact_mod_cast hE.1.pos
      have hw:=abs_le.mp hE.2.2.2
      rw [hL] at hw
      constructor
      · rw [← Real.exp_log qq]; exact Real.exp_le_exp.mpr (by linarith)
      · rw [← Real.exp_log qq]; exact Real.exp_le_exp.mpr (by linarith)
    have hδ' : ∑' f : Fin j → ℕ, (if f ∉ Zs0 (s ^ 3) j K then Zlq f else 0) ≤
        ∑' f:Fin j→ ℕ,(if Zrg (s^3) j (Zqr f) then Zlq f else 0):=by
      refine Summable.tsum_le_tsum (fun f=>?_) (Zcw _) (Zcw _)
      by_cases hf:f∈ Zs0 (s^3) j K
      · rw [if_neg (not_not.mpr hf)]; exact Zep _ f
      · rw [if_pos hf,if_pos (Zac (by linarith) hf)]
    rw [hZ]
    have hc:=Zlt hkj (Zs0 (s^3) j K) (Zsz x k (2* s^3+3) E) h3'
      (Real.exp_le_exp.mpr (by linarith)) hEF hδ'
    have qm:Real.log (xu/ xl)=2*(2* s^3+3):=by
      rw [hxu,hxl,← Real.exp_sub,Real.log_exp]; ring
    rw [qm] at hc
    have t1:(4* s^3+7)*(2*3^ j/ xl)≤1/ s:=by
      rw [← mul_div_assoc,div_le_div_iff₀ qox qn]
      have:=mul_le_mul_of_nonneg_left ql9 qit.le
      have e:(4* s^3+7)*(2*3^ j)* s=3^ j*((4* s^3+7)*2* s):=by ring
      rw [e]; linarith
    have t2:=hδ j hj1 hjn
    have t3:=hO j hkj hjn
    calc _ ≤ (2 * (2 * s ^ 3 + 3) + 1) * (2 * 3 ^ j / xl +
          ∑' f:Fin j→ ℕ,(if Zrg (s^3) j (Zqr f) then Zlq f else 0) +
          Zs4 k (Znm j)):=hc
      _ = (4* s^3+7)*(2*3^ j/ xl)+(4* s^3+7) *
          ∑' f:Fin j→ ℕ,(if Zrg (s^3) j (Zqr f) then Zlq f else 0) +
          (4* s^3+7)* Zs4 k (Znm j):=by ring
      _≤1/ s+1/ s+1/ s:=by linarith
      _=3/ s:=by ring
  have hsumV : |∑ t∈ Ts,Zsl (t- k) (Zs0 (s^3) (t- k) K) (Zsz x k (2* s^3+3) E) -
      Ts.card* Z| ≤ Ts.card*(3/ s):=by
    have e : ∑ t ∈ Ts, Zsl (t - k) (Zs0 (s ^ 3) (t - k) K) (Zsz x k (2 * s ^ 3 + 3) E) -
        Ts.card* Z=∑ t∈ Ts,(Zsl (t- k) (Zs0 (s^3) (t- k) K)
          (Zsz x k (2* s^3+3) E)- Z):=by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [e]
    calc _ ≤ ∑ t ∈ Ts, |Zsl (t - k) (Zs0 (s ^ 3) (t - k) K) (Zsz x k (2 * s ^ 3 + 3) E) - Z| :=
          abs_sum_le_sum_abs _ _
      _≤∑ t∈ Ts,3/ s:=sum_le_sum hV
      _= _:=by rw [sum_const,nsmul_eq_mul]
  have qbd:y= Real.exp ly:=(Real.exp_log hy).symm
  have hyα:y^ Zr9= Real.exp (Zr9* ly):=by rw [Real.rpow_def_of_pos hy,mul_comm]
  have hy2:(2:ℝ)≤ y:=by rw [qbd]; linarith [Real.add_one_le_exp ly]
  have hyinv:2/ y≤1:=by rw [div_le_one hy]; linarith
  have hyy:y≤ y^ Zr9:=Zb6 (by linarith)
  obtain ⟨S,qe0⟩:∃ S,S=∑ N∈ Zjk y,(1:ℝ)/ N:=⟨_,rfl⟩
  have qoi:S= Zrp 2 1 y (y^ Zr9):=by rw [qe0]; exact Zb9 y
  have hu:Real.log (y^ Zr9/ y)=0.001* ly:=by
    rw [Real.log_div (by positivity) hy.ne',Real.log_rpow hy,hα]; ring
  have qdf:((2:ℕ):ℝ)≤ y:=by push_cast; exact hy2
  have hSu:=Zib 2 1 (by norm_num) (by norm_num) qdf hyy
  have hSl:=Zhp 2 1 (by norm_num) (by norm_num) qdf hyy
  rw [hu,← qoi] at hSu hSl
  push_cast at hSu hSl
  have q6:1/ y≤1:=by rw [div_le_one hy]; linarith
  have hSlo:0.0005* ly-1≤ S:=by linarith
  have hShi:S≤0.0005* ly+1:=by linarith
  have q5:0 < S:=by linarith
  obtain ⟨D,qeu⟩:∃ D:ℝ,D=4* s^3+5:=⟨_,rfl⟩
  have hWe : ∑ N ∈ Zjk y, (if Real.log N < a * c43 + Real.log x + (s ^ 3 + 1) ∨
      b* c43+ Real.log x-(s^3+2) < Real.log N then (1:ℝ)/ N else 0)≤ D+2:=by
    have e1:a* c43+ Real.log x+(s^3+1)= ly+ D:=by rw [hac,hL,qeu]; ring
    have e2:b* c43+ Real.log x-(s^3+2)= Zr9* ly- D:=by rw [hbc,hL,hα,qeu]; ring
    rw [e1,e2]
    have hA2:y≤ Real.exp (Zr9* ly- D):=by
      rw [qbd]; exact Real.exp_le_exp.mpr (by rw [hα]; linarith)
    calc _ ≤ ∑ N ∈ Zjk y, ((if Real.log N < ly + D then (1 : ℝ) / N else 0) +
          (if Zr9* ly- D < Real.log N then (1:ℝ)/ N else 0)):=by
          refine sum_le_sum fun N _=>?_
          have:(0:ℝ)≤1/ N:=by positivity
          split_ifs <;> first | linarith | (exfalso; tauto)
      _ = ∑ N ∈ Zjk y, (if Real.log N < ly + D then (1 : ℝ) / N else 0) +
          ∑ N∈ Zjk y,(if Zr9* ly- D < Real.log N then (1:ℝ)/ N else 0) :=
          sum_add_distrib
      _ ≤ Zrp 2 1 y (Real.exp (ly + D)) + Zrp 2 1 (Real.exp (Zr9 * ly - D)) (y ^ Zr9) := by
          apply add_le_add
          · apply Zcl
            intro N hN hP
            have hN0:(0:ℝ) < N:=by exact_mod_cast (Zd1 y N hN).pos
            refine ⟨(Zab hy hN).1,?_⟩
            rw [← Real.exp_log hN0]; exact Real.exp_le_exp.mpr hP.le
          · apply Zcl
            intro N hN hP
            have hN0:(0:ℝ) < N:=by exact_mod_cast (Zd1 y N hN).pos
            refine ⟨?_,(Zab hy hN).2⟩
            rw [← Real.exp_log hN0]; exact Real.exp_le_exp.mpr hP.le
      _ ≤ (D / 2 + 1) + (D / 2 + 1) := by
          apply add_le_add
          · have qv:y≤ Real.exp (ly+ D):=by
              rw [qbd]; exact Real.exp_le_exp.mpr (by linarith)
            have h:=Zib 2 1 (by norm_num) (by norm_num) qdf qv
            rw [Real.log_div (Real.exp_pos _).ne' hy.ne',Real.log_exp] at h
            push_cast at h
            have:ly+ D- ly= D:=by ring
            rw [this] at h; linarith
          · have qo2:((2:ℕ):ℝ)≤ Real.exp (Zr9* ly- D):=by push_cast; linarith
            have hAB:Real.exp (Zr9* ly- D)≤ y^ Zr9:=by
              rw [hyα]; exact Real.exp_le_exp.mpr (by linarith)
            have h:=Zib 2 1 (by norm_num) (by norm_num) qo2 hAB
            have qhw:Real.log (y^ Zr9/ Real.exp (Zr9* ly- D))= D:=by
              rw [hyα,← Real.exp_sub,Real.log_exp]; ring
            rw [qhw] at h
            push_cast at h
            have:2/ Real.exp (Zr9* ly- D)≤1:=by
              rw [div_le_one (Real.exp_pos _)]; linarith
            linarith
      _= D+2:=by ring
  have qhr:(⌈a⌉₊:ℝ) < a+1:=Nat.ceil_lt_add_one ha0
  have hceil':a≤⌈a⌉₊:=Nat.le_ceil a
  have hfl:(⌊b⌋₊:ℝ)≤ b:=Nat.floor_le hb0
  have hfl':b-1 < ⌊b⌋₊:=by have:=Nat.lt_floor_add_one b; linarith
  have qe5:(b- a)* c43=0.001* ly-(6* s^3+7):=by
    rw [sub_mul,hac,hbc]; ring
  have hab:a≤ b:=by
    have:0≤(b- a)* c43:=by rw [qe5]; linarith
    linarith [nonneg_of_mul_nonneg_left this qt]
  have qh:⌈a⌉₊≤⌊b⌋₊+1:=by
    have:(⌈a⌉₊:ℝ) < ⌊b⌋₊+2:=by linarith
    have:⌈a⌉₊ < ⌊b⌋₊+2:=by exact_mod_cast this
    omega
  have qbq:(Ts.card:ℝ)=⌊b⌋₊+1-⌈a⌉₊:=by
    rw [hTs,Nat.card_Icc,Nat.cast_sub qh]; push_cast; ring
  have qpr:b- a-1≤ Ts.card:=by rw [qbq]; linarith
  have qou:(Ts.card:ℝ)≤ b- a+1:=by rw [qbq]; linarith
  have hTc1:(Ts.card:ℝ)* c43≤0.001* ly-(6* s^3+7)+ c43:=by
    have:=mul_le_mul_of_nonneg_right qou qt.le
    rw [add_mul,qe5] at this; linarith
  have hTc2:0.001* ly-(6* s^3+7)- c43≤(Ts.card:ℝ)* c43:=by
    have:=mul_le_mul_of_nonneg_right qpr qt.le
    rw [sub_mul,qe5] at this; linarith
  have hT4 : (Ts.card : ℝ) ≤ 0.004 * ly + 1 := by
    have:b- a≤4*((b- a)* c43):=by
      have:=mul_le_mul_of_nonneg_left hc4 (sub_nonneg.mpr hab); linarith
    rw [qe5] at this; linarith
  obtain ⟨Num,qko⟩:∃ Num,Num=∑ N∈ Zjk y,
      (if Zs8 x N∈ E then (1:ℝ)/ N else 0):=⟨_,rfl⟩
  have hP:Zqc (Zjk y) (fun N=>Zs8 x N∈ E)= Num/ S:=by
    rw [qko,qe0]; rfl
  have hWb:=Zq2 (Zjk y) (fun N=>¬ Zsr (s^3) n₀ N)
  rw [← qe0] at hWb
  rw [← qko] at hD
  rw [← hZ]
  refine ⟨Ts.card/ S,(Num- Ts.card* Z)/ S,?_,?_,?_⟩
  · rw [hP]; field_simp; ring
  · have qk4 : |Num - Ts.card * Z| ≤ (n₀ + 2) * (Zqc (Zjk y)
        (fun N=>¬ Zsr (s^3) n₀ N)* S)+(D+2)+ Ts.card*(3/ s):=by
      have h1:=abs_sub_le Num (∑ t∈ Ts,Zsl (t- k) (Zs0 (s^3) (t- k) K)
        (Zsz x k (2* s^3+3) E)) (Ts.card* Z)
      have key:∀ A B:ℝ,|Num-∑ t∈ Ts,Zsl (t- k) (Zs0 (s^3) (t- k) K)
          (Zsz x k (2* s^3+3) E)| ≤ (n₀+2)* A+ B →
          A= Zqc (Zjk y) (fun N=>¬ Zsr (s^3) n₀ N)* S→ B≤ D+2 →
          |Num- Ts.card* Z| ≤ (n₀+2)*(Zqc (Zjk y)
            (fun N=>¬ Zsr (s^3) n₀ N)* S)+(D+2)+ Ts.card*(3/ s):=by
        intro A B h hA hB
        rw [hA] at h
        linarith
      exact key _ _ hD (by convert hWb) (by convert hWe)
    rw [abs_div,abs_of_pos q5,div_le_div_iff₀ q5 qn]
    have hWS:(D+2)* s≤12500* S:=by
      have:(D+2)* s=4* s^4+7* s:=by rw [qeu]; ring
      rw [this]; linarith
    have hTS:Ts.card*(3/ s)* s≤60* S:=by
      rw [mul_assoc,div_mul_cancel₀ _ qn.ne']; linarith
    have hBS:(n₀+2)*(Zqc (Zjk y) (fun N=>¬ Zsr (s^3) n₀ N)* S)* s≤ S:=by
      have:=mul_le_mul_of_nonneg_right hB (mul_nonneg q5.le qn.le)
      rw [show (1/ s)*(S* s)= S by field_simp] at this
      linarith
    calc |Num- Ts.card* Z| * s≤((n₀+2)*(Zqc (Zjk y)
        (fun N=>¬ Zsr (s^3) n₀ N)* S)+(D+2)+ Ts.card*(3/ s))* s :=
          mul_le_mul_of_nonneg_right qk4 qn.le
      _ = (n₀+2)*(Zqc (Zjk y) (fun N=>¬ Zsr (s^3) n₀ N)* S)* s +
          (D+2)* s+ Ts.card*(3/ s)* s:=by ring
      _≤ S+12500* S+60* S:=by linarith
      _≤13000* S:=by linarith
  · have e : Ts.card / S * (c43 / 2) - 1 = (Ts.card * c43 - 2 * S) / (2 * S) := by
      field_simp
    have h2S:0 < 2* S:=by linarith
    rw [e,abs_div,abs_of_pos h2S,div_le_div_iff₀ h2S qn]
    have qpk : |(Ts.card:ℝ)* c43-2* S| ≤ 6* s^3+12:=by
      rw [abs_le]; constructor <;> linarith
    calc |(Ts.card:ℝ)* c43-2* S| * s≤(6* s^3+12)* s :=
          mul_le_mul_of_nonneg_right qpk qn.le
      _=6* s^4+12* s:=by ring
      _≤10^4*(2* S):=by linarith
def Zjt (C₁ c₁:ℝ):Prop :=
  ∀ (n : ℕ) (y : ℝ), 1 ≤ n → (2 : ℝ) ^ (3 * n) ≤ y → y ≤ y ^ Zr9 →
    4*((2:ℝ)^(3* n))^2≤ y* Zrp 2 1 y (y^ Zr9) →
    ∀ (Q : List ℕ → Prop) [DecidablePred Q],
      Zqc (Zjk y) (fun N => Q (Zqb n N)) ≤
        C₁*(2:ℝ)^(-(c₁* n))+∑' f:Fin n→ ℕ,if Q (Zqr f) then Zlq f else 0
lemma Zpu {s x y β:ℝ} (hs:10^6≤ s) (hL:Real.log x= s^4)
     (hy:0 < y) (hly:Real.log y= β* Real.log x) (hβ1:Zr9≤ β) :
     1≤ n0f s∧(2:ℝ)^(3* n0f s)≤ y∧ y≤ y^ Zr9 ∧
      4*((2:ℝ)^(3* n0f s))^2≤ y* Zrp 2 1 y (y^ Zr9):=by
   obtain ⟨qn,hs2,hs3,hs4⟩:=Zsi hs
   obtain ⟨qb4,qdn⟩:=Zlg s
   have hl2:=Real.log_two_lt_d9
   have qgp:0 < Real.log 2:=Real.log_pos one_lt_two
   have hb1:(1.001:ℝ)≤ β:=hβ1
   rw [hL] at hly
   have qdr:1.001* s^4≤ Real.log y:=by
     rw [hly]; exact mul_le_mul_of_nonneg_right hb1 (by positivity)
   have qbd:y= Real.exp (Real.log y):=(Real.exp_log hy).symm
   have hy2:(2:ℝ)≤ y:=by rw [qbd]; linarith [Real.add_one_le_exp (Real.log y)]
   have hyy:y≤ y^ Zr9:=Zb6 (by linarith)
   have hn2:(n0f s:ℝ)* Real.log 2≤ s^4/10*0.6931471808 :=
     mul_le_mul qb4 hl2.le qgp.le (by positivity)
   have e2:∀ m:ℕ,(2:ℝ)^ m= Real.exp (m* Real.log 2):=fun m=>by
     rw [← Real.log_pow,Real.exp_log (by positivity)]
   refine ⟨?_,?_,hyy,?_⟩
   · have:(0:ℝ) < n0f s:=by linarith
     exact_mod_cast this
   · rw [e2,qbd]; apply Real.exp_le_exp.mpr; push_cast; linarith
   · have hu:Real.log (y^ Zr9/ y)=0.001* Real.log y:=by
      rw [Real.log_div (by positivity) hy.ne',Real.log_rpow hy]; norm_num [Zr9]; ring
     have qdf:((2:ℕ):ℝ)≤ y:=by push_cast; exact hy2
     have hSl:=Zhp 2 1 (by norm_num) (by norm_num) qdf hyy
     rw [hu] at hSl
     push_cast at hSl
     have q6:1/ y≤1:=by rw [div_le_one hy]; linarith
     have hS1:1≤ Zrp 2 1 y (y^ Zr9):=by linarith
     have h4:4*((2:ℝ)^(3* n0f s))^2≤ y:=by
      rw [← pow_mul,show (4:ℝ)=2^2 by norm_num,← pow_add,e2,qbd]
      apply Real.exp_le_exp.mpr; push_cast; linarith
     calc _≤ y:=h4
      _= y*1:=(mul_one y).symm
      _≤ _:=mul_le_mul_of_nonneg_left hS1 hy.le
lemma Zfn {s x y β:ℝ} (hs:10^6≤ s) (hx:0 < x) (hL:Real.log x= s^4)
  (hy:0 < y) (hly:Real.log y= β* Real.log x) (hβ2:β≤ Zr9^2) {N:ℕ}
  (hN:N∈ Zjk y)
  (qlg:¬ (((Zqb (n0f s) N).sum:ℕ):ℝ)≤2*(n0f s:ℕ)-(n0f s:ℕ)/10) :
  Zri x N:=by
 obtain ⟨qn,hs2,hs3,hs4⟩:=Zsi hs
 obtain ⟨qb4,qdn⟩:=Zlg s
 set n₀:=n0f s
 have hl2:=Real.log_two_lt_d9
 have qco:=Real.log_two_gt_d9
 have qgp:0 < Real.log 2:=Real.log_pos one_lt_two
 have hl3:=Zh3
 have qg2:0 < Real.log 3:=Real.log_pos (by norm_num)
 have hb2:β≤1.002001:=by
  have:Zr9^2=1.002001:=by norm_num [Zr9]
  linarith
 rw [hL] at hly
 have qdi:Real.log y≤1.002001* s^4:=by
  rw [hly]; exact mul_le_mul_of_nonneg_right hb2 (by positivity)
 refine ⟨n₀,?_⟩
 set S':=(Zqb n₀ N).sum
 set M:=syr^[n₀] N
 have qn8:=Zfh n₀ N
 have qbe:=Zhm (Zqb n₀ N)
 rw [Zff] at qbe
 have hR:(2:ℝ)^ S'* M≤3^ n₀* N+3^ n₀*2^ S':=by
  have h1:((2^ S'* M:ℕ):ℝ)=((3^ n₀* N+ Znz (Zqb n₀ N):ℕ):ℝ):=by
      rw [qn8]
  push_cast at h1
  have h2:(Znz (Zqb n₀ N):ℝ)≤3^ n₀*2^ S':=by exact_mod_cast qbe
  linarith
 have hN0:(0:ℝ) < N:=by exact_mod_cast (Zd1 y N hN).pos
 have hNy:=(Zab hy hN).2
 have hyα:y^ Zr9= Real.exp (1.001* Real.log y):=by
  rw [Real.rpow_def_of_pos hy,mul_comm]; rfl
 have e3:(3:ℝ)^ n₀= Real.exp (n₀* Real.log 3):=by
  rw [← Real.log_pow,Real.exp_log (by positivity)]
 have e2:(2:ℝ)^ S'= Real.exp (S'* Real.log 2):=by
  rw [← Real.log_pow,Real.exp_log (by positivity)]
 have hx2:x/2= Real.exp (s^4- Real.log 2):=by
  rw [Real.exp_sub,← hL,Real.exp_log hx,Real.exp_log two_pos]
 have qi6:1.9*(n₀:ℝ) < S':=by have:=not_le.mp qlg; linarith
 have hn3:(n₀:ℝ)* Real.log 3≤ n₀*1.2:=mul_le_mul_of_nonneg_left hl3.le (by positivity)
 have hS2:1.9*(n₀:ℝ)* Real.log 2≤ S'* Real.log 2 :=
  mul_le_mul_of_nonneg_right qi6.le qgp.le
 have hS2':1.9*(n₀:ℝ)*0.6931471803≤1.9*(n₀:ℝ)* Real.log 2 :=
  mul_le_mul_of_nonneg_left qco.le (by positivity)
 have hA:(3:ℝ)^ n₀* N≤ x/2*2^ S':=by
  calc (3:ℝ)^ n₀* N≤3^ n₀* y^ Zr9:=mul_le_mul_of_nonneg_left hNy (by positivity)
      _= Real.exp (n₀* Real.log 3+1.001* Real.log y):=by rw [e3,hyα,Real.exp_add]
      _≤ Real.exp (s^4- Real.log 2+ S'* Real.log 2):=Real.exp_le_exp.mpr (by linarith)
      _= x/2*2^ S':=by rw [hx2,e2,Real.exp_add]
 have hB:(3:ℝ)^ n₀≤ x/2:=by
  rw [e3,hx2]; exact Real.exp_le_exp.mpr (by linarith)
 have qh5:(0:ℝ) < 2^ S':=by positivity
 have:(2:ℝ)^ S'* M≤2^ S'* x:=by
  have:=mul_le_mul_of_nonneg_right hB qh5.le
  nlinarith
 exact le_of_mul_le_mul_left this qh5
lemma Zg2 {C₁ c₁:ℝ} (hP:Zjt C₁ c₁) {s x y β:ℝ} (hs:10^6≤ s)
  (hx:0 < x) (hL:Real.log x= s^4) (hy:0 < y) (hly:Real.log y= β* Real.log x)
  (hβ1:Zr9≤ β) (hβ2:β≤ Zr9^2) :
  Zqc (Zjk y) (fun N=>¬ Zri x N) ≤
      C₁*(2:ℝ)^(-(c₁*(n0f s:ℕ)))+2* Real.exp (-((n0f s:ℕ)/6400:ℝ)):=by
 classical
 obtain ⟨h1,h2,h3,h4⟩:=Zpu hs hL hy hly hβ1
 set n₀:=n0f s
 have qal:Zqc (Zjk y) (fun N=>¬ Zri x N)≤ Zqc (Zjk y)
      (fun N=>(((Zqb n₀ N).sum:ℕ):ℝ)≤2*(n₀:ℕ)-(n₀:ℕ)/10) :=
  Zio _ fun N hN hnp=>by
      by_contra hc; exact hnp (Zfn hs hx hL hy hly hβ2 hN hc)
 refine qal.trans ((hP n₀ y h1 h2 h3 h4
  (fun l=>((l.sum:ℕ):ℝ)≤2*(n₀:ℕ)-(n₀:ℕ)/10)).trans (add_le_add le_rfl ?_))
 have hg:=Zgx n₀
 have hn0:(0:ℝ) < n₀:=by exact_mod_cast h1
 have e:((n₀:ℝ)/80)^2/ n₀= n₀/6400:=by field_simp; ring
 rw [e] at hg
 have:Real.exp (-((n₀:ℝ)/80))≤ Real.exp (-((n₀:ℝ)/6400)) :=
  Real.exp_le_exp.mpr (by linarith)
 refine le_trans (le_of_eq ?_) (hg.trans (by linarith))
 rfl
lemma Zrb {C₁ c₁:ℝ} (hP:Zjt C₁ c₁) {s x y β:ℝ} (hs:10^6≤ s)
   (hL:Real.log x= s^4) (hy:0 < y) (hly:Real.log y= β* Real.log x)
   (hβ1:Zr9≤ β) :
   Zqc (Zjk y) (fun N=>¬ Zsr (s^3) (n0f s) N) ≤
      C₁*(2:ℝ)^(-(c₁*(n0f s:ℕ)))+2*(n0f s:ℕ) *
       (Real.exp (-((s^3/8)^2/(n0f s:ℕ)))+ Real.exp (-(s^3/8))):=by
 classical
 obtain ⟨h1,h2,h3,h4⟩:=Zpu hs hL hy hly hβ1
 set n₀:=n0f s
 have qal:Zqc (Zjk y) (fun N=>¬ Zsr (s^3) n₀ N)≤ Zqc (Zjk y)
      (fun N=>Zrg (s^3) n₀ (Zqb n₀ N)) :=
   Zio _ fun N _ hng=>by
      rw [Zbg,not_not] at hng; exact hng
 refine qal.trans ((hP n₀ y h1 h2 h3 h4 (Zrg (s^3) n₀)).trans (add_le_add le_rfl ?_))
 have hg:=Zfp n₀ (lam:=s^3) (by positivity)
 refine le_trans (le_of_eq ?_) hg
 rfl
lemma Zhl {s : ℝ} (hs : 10 ^ 6 ≤ s) {j : ℕ} (hj1 : 1 ≤ j) (hjn : (j : ℝ) ≤ s ^ 4 / 10) :
    2 * (j : ℝ) * (Real.exp (-((s ^ 3 / 8) ^ 2 / j)) + Real.exp (-(s ^ 3 / 8))) ≤
      4*(s^4/10)* Real.exp (-s):=by
  obtain ⟨qn,hs2,hs3,hs4⟩:=Zsi hs
  have hj0:(0:ℝ) < j:=by exact_mod_cast hj1
  have h6:10^6* s^5≤ s^6:=by
    nlinarith [mul_le_mul_of_nonneg_left hs (pow_nonneg qn.le 5)]
  have h5:10^6* s^4≤ s^5:=by
    nlinarith [mul_le_mul_of_nonneg_left hs (pow_nonneg qn.le 4)]
  have hA : Real.exp (-((s ^ 3 / 8) ^ 2 / j)) ≤ Real.exp (-s) := by
    apply Real.exp_le_exp.mpr
    have:s≤(s^3/8)^2/ j:=by
      rw [le_div_iff₀ hj0]
      have:s* j≤ s*(s^4/10):=mul_le_mul_of_nonneg_left hjn qn.le
      have e:s*(s^4/10)= s^5/10:=by ring
      have e2:(s^3/8)^2= s^6/64:=by ring
      rw [e2]; linarith
    linarith
  have hB:Real.exp (-(s^3/8))≤ Real.exp (-s) :=
    Real.exp_le_exp.mpr (by linarith)
  have hX:=Real.exp_pos (-s)
  calc 2 * (j : ℝ) * (Real.exp (-((s ^ 3 / 8) ^ 2 / j)) + Real.exp (-(s ^ 3 / 8)))
      ≤ 2 * (j : ℝ) * (Real.exp (-s) + Real.exp (-s)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
    _=4* j* Real.exp (-s):=by ring
    _ ≤ 4 * (s ^ 4 / 10) * Real.exp (-s) := by
        apply mul_le_mul_of_nonneg_right _ hX.le; linarith
set_option maxHeartbeats 4000000 in
open Classical in
theorem Zes : Zdx := by
  intro h19 qpd
  obtain ⟨C₁,c₁,hc₁,hP⟩:=Zcb h19
  have hPT:Zjt C₁ c₁:=fun n y h1 h2 h3 h4 Q _=>hP n y h1 h2 h3 h4 Q
  obtain ⟨C₂,hC₂⟩:=(Zjz.mp qpd) 2 (by norm_num)
  obtain ⟨C₁',qfb⟩:∃ C,C= max C₁ 0:=⟨_,rfl⟩
  obtain ⟨C₂',qew⟩:∃ C,C= max C₂ 0:=⟨_,rfl⟩
  have qjk:0≤ C₁':=qfb ▸ le_max_right _ _
  have qoy:0≤ C₂':=qew ▸ le_max_right _ _
  have qhp:C₁≤ C₁':=qfb ▸ le_max_left _ _
  have qli:C₂≤ C₂':=qew ▸ le_max_left _ _
  obtain ⟨q₁,hq₁⟩:∃ q,q= c₁* Real.log 2:=⟨_,rfl⟩
  have qd9:0 < q₁:=hq₁ ▸ mul_pos hc₁ (Real.log_pos one_lt_two)
  have qpi:=(tendsto_order.1 (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9)).2 (1/4)
    (by norm_num)
  have qo1:=(tendsto_order.1 (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5)).2
    (1/(4*(C₁'+1))) (by positivity)
  have hev : ∀ᶠ s : ℝ in atTop, 10 ^ 6 ≤ s ∧ s ^ 9 * Real.exp (-s) < 1 / 4 ∧
      s^5* Real.exp (-s) < 1/(4*(C₁'+1))∧2*10^9* C₂'+1≤ s∧20/ q₁≤ s:=by
    filter_upwards [eventually_ge_atTop (10^6),qpi,qo1,
      eventually_ge_atTop (2*10^9* C₂'+1),eventually_ge_atTop (20/ q₁)]
      with s h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨s₀,hs₀⟩:=eventually_atTop.mp hev
  obtain ⟨M,hM⟩:∃ M:ℝ,M= max s₀ (10^6):=⟨_,rfl⟩
  have qq:0 < M:=lt_of_lt_of_le (by norm_num) (hM ▸ le_max_right _ _)
  obtain ⟨q,hq⟩:∃ q:ℝ,q= min q₁ (1/6400):=⟨_,rfl⟩
  have hq0:0 < q:=hq ▸ lt_min qd9 (by norm_num)
  have qn5:q≤ q₁:=hq ▸ min_le_left _ _
  have qpv:q≤1/6400:=hq ▸ min_le_right _ _
  obtain ⟨c,hc⟩:∃ c:ℝ,c= min (1/4) (q/10):=⟨_,rfl⟩
  have qt:0 < c:=hc ▸ lt_min (by norm_num) (by positivity)
  have hc4:c≤1/4:=hc ▸ min_le_left _ _
  have hcq:c≤ q/10:=hc ▸ min_le_right _ _
  refine ⟨c,(C₁'+2)* Real.exp q+2*10^5,Real.exp (M^4),qt,fun x hx=>?_⟩
  have qu:0 < x:=lt_of_lt_of_le (Real.exp_pos _) hx
  have hLx:M^4≤ Real.log x:=by
    rw [← Real.log_exp (M^4)]; exact Real.log_le_log (Real.exp_pos _) hx
  have hL0:0≤ Real.log x:=le_trans (by positivity) hLx
  obtain ⟨s,qa1⟩:∃ s:ℝ,s= Real.log x^((4:ℕ)⁻¹:ℝ):=⟨_,rfl⟩
  have hL:Real.log x= s^4:=by rw [qa1,Real.rpow_inv_natCast_pow hL0 (by norm_num)]
  have hsM:M≤ s:=by
    have:=Real.rpow_le_rpow (by positivity) hLx (by norm_num:(0:ℝ)≤((4:ℕ)⁻¹:ℝ))
    rwa [Real.pow_rpow_inv_natCast qq.le (by norm_num),← qa1] at this
  obtain ⟨hs,h9,h5,hCs,hqs⟩:=hs₀ s (le_trans (hM ▸ le_max_left _ _) hsM)
  obtain ⟨qn,hs2,hs3,hs4⟩:=Zsi hs
  have hs1:(1:ℝ)≤ s:=by linarith
  have qlr:1≤ Real.log x:=by rw [hL]; nlinarith
  have hx1:1≤ x:=by
    rw [← Real.exp_log qu]; exact Real.one_le_exp (by linarith)
  obtain ⟨qb4,qdn⟩:=Zlg s
  obtain ⟨hku,hkl⟩:=Zmq s
  set n₀:=n0f s with hn₀
  set k:=kf s with hk
  have qp4:1≤ n₀:=by
    have:(0:ℝ) < n₀:=by linarith
    exact_mod_cast this
  have hk1:1≤ k:=by
    have:(0:ℝ) < k:=by linarith
    exact_mod_cast this
  set X:=Real.exp (-s) with hX
  have hX0:0 < X:=Real.exp_pos _
  have e2:(2:ℝ)^(-(c₁*(n₀:ℕ)))= Real.exp (-(q₁* n₀)):=by
    rw [Real.rpow_def_of_pos two_pos,hq₁]; congr 1; ring
  have hαα:Zr9≤ Zr9^2:=by norm_num [Zr9]
  have q6:0 < x^ Zr9:=Real.rpow_pos_of_pos qu _
  have hy2:0 < x^(Zr9^2):=Real.rpow_pos_of_pos qu _
  have qdr:Real.log (x^ Zr9)= Zr9* Real.log x:=Real.log_rpow qu _
  have qdi:Real.log (x^(Zr9^2))= Zr9^2* Real.log x:=Real.log_rpow qu _
  have hxc:0≤ x^(-c):=by positivity
  have hA : ∀ y β : ℝ, 0 < y → Real.log y = β * Real.log x → Zr9 ≤ β → β ≤ Zr9 ^ 2 →
      Zqc (Zjk y) (fun N => ¬ Zri x N) ≤
        ((C₁'+2)* Real.exp q+2*10^5)* x^(-c):=by
    intro y β hy hly hb1 hb2
    have h:=Zg2 hPT hs qu hL hy hly hb1 hb2
    rw [e2] at h
    set E':=Real.exp (-(q* n₀))
    have t1:C₁* Real.exp (-(q₁* n₀))≤ C₁'* E':=by
      apply mul_le_mul qhp (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le qjk
      have:=mul_le_mul_of_nonneg_right qn5 (show (0:ℝ)≤ n₀ by positivity)
      linarith
    have t2:Real.exp (-((n₀:ℝ)/6400))≤ E':=by
      apply Real.exp_le_exp.mpr
      have:=mul_le_mul_of_nonneg_right qpv (show (0:ℝ)≤ n₀ by positivity)
      linarith
    have t3:E'≤ Real.exp q* x^(-(q/10)):=by
      rw [Real.rpow_def_of_pos qu,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hL]
      have:=mul_le_mul_of_nonneg_left qdn.le hq0.le
      linarith
    have t4:x^(-(q/10))≤ x^(-c):=Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hE'0:0 < E':=Real.exp_pos _
    calc _ ≤ C₁ * Real.exp (-(q₁ * n₀)) + 2 * Real.exp (-((n₀ : ℝ) / 6400)) := h
      _≤ C₁'* E'+2* E':=by linarith
      _=(C₁'+2)* E':=by ring
      _ ≤ (C₁'+2)*(Real.exp q* x^(-c)):=by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact t3.trans (mul_le_mul_of_nonneg_left t4 (Real.exp_pos _).le)
      _≤ _:=by nlinarith
  have hδ : ∀ j, 1 ≤ j → j ≤ n₀ → (4 * s ^ 3 + 7) *
      ∑' f:Fin j→ ℕ,(if Zrg (s^3) j (Zqr f) then Zlq f else 0)≤1/ s:=by
    intro j hj1 hjn
    have hj:(j:ℝ)≤ s^4/10:=le_trans (by exact_mod_cast hjn) qb4
    have h1:=Zfp j (lam:=s^3) (by positivity)
    have h2:=Zhl hs hj1 hj
    have ht0:0≤∑' f:Fin j→ ℕ,(if Zrg (s^3) j (Zqr f) then Zlq f else 0) :=
      tsum_nonneg fun f=>Zep _ f
    rw [le_div_iff₀ qn]
    have h7:4* s^3+7≤5* s^3:=by linarith
    have h89:s^8* X≤ s^9* X :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs1 (by norm_num)) hX0.le
    calc (4 * s ^ 3 + 7) * (∑' f : Fin j → ℕ,
          (if Zrg (s^3) j (Zqr f) then Zlq f else 0))* s
        ≤ (5* s^3)*(4*(s^4/10)* X)* s:=by
          apply mul_le_mul_of_nonneg_right _ qn.le
          exact mul_le_mul h7 (h1.trans h2) ht0 (by positivity)
      _=2*(s^8* X):=by ring
      _≤1:=by linarith
  have hO : ∀ j, k ≤ j → j ≤ n₀ → (4 * s ^ 3 + 7) * Zs4 k (Znm j) ≤ 1 / s := by
    intro j hkj _
    have h:=hC₂ k j hk1 hkj
    have hk0:(0:ℝ) < k:=by exact_mod_cast hk1
    rw [Real.rpow_neg hk0.le,Real.rpow_two] at h
    have hk2:s^4/(2*10^4)≤ k:=by linarith
    have hk2':(s^4/(2*10^4))^2≤(k:ℝ)^2:=pow_le_pow_left₀ (by positivity) hk2 2
    have hC:2*10^9* C₂'≤ s^4:=by linarith
    have qja:Zs4 k (Znm j)≤ C₂'*((k:ℝ)^2)⁻¹ :=
      h.trans (mul_le_mul_of_nonneg_right qli (by positivity))
    have hsk:(4* s^3+7)* s≤5* s^4:=by nlinarith
    have p1:C₂'*((4* s^3+7)* s)≤ C₂'*(5* s^4):=mul_le_mul_of_nonneg_left hsk qoy
    have p2:(5* s^4)*(2*10^9* C₂')≤(5* s^4)* s^4 :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    have e:(s^4/(2*10^4))^2= s^4* s^4/(4*10^8):=by ring
    have key:(4* s^3+7)* C₂'* s≤(k:ℝ)^2:=by nlinarith
    calc (4 * s ^ 3 + 7) * Zs4 k (Znm j) ≤ (4 * s ^ 3 + 7) * (C₂' * ((k : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left qja (by positivity)
      _=(4* s^3+7)* C₂'* s/(k:ℝ)^2/ s:=by field_simp
      _≤(k:ℝ)^2/(k:ℝ)^2/ s:=by gcongr
      _=1/ s:=by rw [div_self (by positivity)]
  have hB : ∀ y β : ℝ, 0 < y → Real.log y = β * Real.log x → Zr9 ≤ β →
      ((n₀:ℝ)+2)* Zqc (Zjk y) (fun N=>¬ Zsr (s^3) n₀ N)≤1/ s:=by
    intro y β hy hly hb1
    have h:=Zrb hPT hs hL hy hly hb1
    rw [← hn₀] at h
    have h2:=Zhl hs qp4 qb4
    rw [e2] at h
    have t1 : C₁ * Real.exp (-(q₁ * n₀)) ≤ C₁' * X := by
      apply mul_le_mul qhp (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le qjk
      have p1:20≤ q₁* s:=by
        have:=mul_le_mul_of_nonneg_left hqs qd9.le
        rwa [mul_div_cancel₀ _ qd9.ne'] at this
      have p2:=mul_le_mul_of_nonneg_right p1 (show (0:ℝ)≤ s^3 by positivity)
      have p3:=mul_le_mul_of_nonneg_left qdn.le qd9.le
      have p4:=mul_le_mul_of_nonneg_left (show (20:ℝ)≤ s^4 by linarith) qd9.le
      have e:q₁* s* s^3= q₁* s^4:=by ring
      nlinarith
    have hP0:=Ze5 (Zjk y) (fun N=>¬ Zsr (s^3) n₀ N)
    have hPb : Zqc (Zjk y) (fun N => ¬ Zsr (s ^ 3) n₀ N) ≤
        C₁'* X+4*(s^4/10)* X:=by linarith
    have h5':=(lt_div_iff₀ (by positivity)).mp h5
    have hC5:C₁'*(s^5* X)≤(C₁'+1)*(s^5* X):=by
      have:0≤ s^5* X:=by positivity
      linarith
    rw [le_div_iff₀ qn]
    calc ((n₀:ℝ)+2)* Zqc (Zjk y) (fun N=>¬ Zsr (s^3) n₀ N)* s
        ≤ (s^4/5)*(C₁'* X+4*(s^4/10)* X)* s:=by
          apply mul_le_mul_of_nonneg_right _ qn.le
          exact mul_le_mul (by linarith) hPb hP0 (by positivity)
      _=0.2*(C₁'*(s^5* X))+0.08*(s^9* X):=by ring
      _≤1:=by nlinarith
  refine ⟨hA _ _ q6 qdr le_rfl hαα,hA _ _ hy2 qdi hαα le_rfl,fun E=>?_⟩
  obtain ⟨ρ1,e₁,hP1,he1,hr1⟩:=Zgf hs qu hL q6 qdr le_rfl hαα
    (hB _ _ q6 qdr le_rfl) hδ hO E
  obtain ⟨ρ2,e₂,hP2,he2,hr2⟩:=Zgf hs qu hL hy2 qdi hαα le_rfl
    (hB _ _ hy2 qdi hαα) hδ hO E
  have hη:(10:ℝ)^4/ s≤1/2:=by rw [div_le_iff₀ qn]; linarith
  have hr:=Zka (c:=c43/2) (by linarith [Zqm]) (Zfa _ _)
    (Zkk _ _) hP1 hP2 hr1 hr2 hη
  have qpb : |e₁| ≤ 1:=he1.trans (by rw [div_le_one qn]; linarith)
  have qa4 : |Zqc (Zjk (x ^ Zr9)) (fun N => Zs8 x N ∈ E) -
      Zqc (Zjk (x^(Zr9^2))) (fun N=>Zs8 x N∈ E)| ≤ 2*10^5*(1/ s):=by
    have p:4*(10^4/ s)*(1 + |e₁|)≤4*(10^4/ s)*2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have:(10:ℝ)^4/ s=10^4*(1/ s):=by ring
    have h13:(13000:ℝ)/ s=13000*(1/ s):=by ring
    have hs':0 < 1/ s:=by positivity
    rw [this] at p hr; rw [h13] at he1 he2
    linarith
  have hsc:1/ s≤ Real.log x^(-c):=by
    rw [Real.rpow_neg hL0,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [qa1]
    exact Real.rpow_le_rpow_of_exponent_le qlr (by norm_num; linarith)
  have hlc:0≤ Real.log x^(-c):=by positivity
  calc _ ≤ 2 * 10 ^ 5 * (1 / s) := qa4
    _≤2*10^5* Real.log x^(-c):=by gcongr
    _ ≤ _ := by
        have:0≤(C₁'+2)* Real.exp q:=by positivity
        nlinarith
end TaoCollatz
end Tao_Sec5

section Tao_Sec7Reduce
open Finset
namespace TaoCollatz
noncomputable abbrev Zst (n:ℕ):ZMod (3^ n):=(2:ZMod (3^ n))⁻¹
lemma Zhy (n:ℕ):(2:ZMod (3^ n))* Zst n=1 :=
 ZMod.mul_inv_of_unit _ (Zls n)
noncomputable def Zmz (n:ℕ):List ℕ→ ZMod (3^ n)
 | []=>0
 | a :: l=>Zst n^ a*(1+3* Zmz n l)
lemma Zw (n:ℕ) (l:List ℕ) (a:ℕ) :
   Zmz n (l ++ [a])= Zmz n l+3^ l.length* Zst n^(l.sum+ a):=by
 induction l with
 | nil=>simp [Zmz]
 | cons b l ih =>
   simp only [List.cons_append,Zmz,ih,List.length_cons,List.sum_cons]
   ring
lemma Zjh (n k:ℕ):((2:ZMod (3^ n))^ k)⁻¹= Zst n^ k :=
 ZMod.inv_eq_of_mul_eq_one _ _ _ (by rw [← mul_pow,Zhy,one_pow])
lemma Zgc (n:ℕ):Zne n []=0:=by simp [Zne,Znz]
lemma Zfo (n a:ℕ) (l:List ℕ) :
  Zne n (a :: l)=3^ l.length* Zst n^(a+ l.sum)+ Zne n l:=by
 have h:=Zdm n [a] l
 simp only [List.singleton_append] at h
 rw [h]
 have h1:Zne n [a]= Zst n^ a:=by
  rw [Zne]; simp [Znz,Zjh]
 rw [h1,pow_add,Zjh]
 ring
lemma Zaa (n:ℕ) (l:List ℕ):Zne n l= Zmz n l.reverse:=by
 induction l with
 | nil=>simp [Zgc,Zmz]
 | cons a l ih =>
   rw [Zfo,ih,List.reverse_cons,Zw,List.length_reverse,
      List.sum_reverse]
   ring
noncomputable def Zr0 (n:ℕ):ℕ→ ZMod (3^ n)→ ℂ
 | 0,_=>1
 | k+1,x=>∑' a:ℕ,(((1/2:ℝ)^(a+1):ℝ):ℂ)* ψ3 n (-(x* Zst n^(a+1))) *
    Zr0 n k (3* x* Zst n^(a+1))
lemma Zaw (a:ℕ) (z w:ℂ) (hz:‖z‖≤1) (hw:‖w‖≤1) :
  ‖(((1/2:ℝ)^ a:ℝ):ℂ)* z* w‖≤(1/2:ℝ)^ a:=by
 rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
 calc (1/2:ℝ)^ a*‖z‖*‖w‖≤(1/2:ℝ)^ a*1*1:=by gcongr
  _= _:=by ring
lemma Zz:Summable fun a:ℕ=>(1/2:ℝ)^(a+1) :=
 Zax.summable
lemma Zcs (n:ℕ):∀ k x,‖Zr0 n k x‖≤1
  | 0,x=>by simp [Zr0]
  | k + 1, x => by
    simp only [Zr0]
    have hb : ∀ a : ℕ, ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) * ψ3 n (-(x * Zst n ^ (a + 1))) *
        Zr0 n k (3* x* Zst n^(a+1))‖≤(1/2:ℝ)^(a+1):=fun a =>
      Zaw _ _ _ (Zph _ _).le (Zcs n k _)
    have hs:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hb Zz
    calc _ ≤ ∑' a : ℕ, ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) * ψ3 n (-(x * Zst n ^ (a + 1))) *
          Zr0 n k (3* x* Zst n^(a+1))‖:=norm_tsum_le_tsum_norm hs
      _≤∑' a:ℕ,(1/2:ℝ)^(a+1):=hs.tsum_le_tsum hb Zz
      _=1:=Zax.tsum_eq
lemma Zil {k:ℕ} (a:ℕ) (f:Fin k→ ℕ) :
  Zqr (Fin.cons a f:Fin (k+1)→ ℕ)=(a+1) :: Zqr f:=by
 simp [Zqr,List.ofFn_succ]
lemma Zd4 {k:ℕ} (a:ℕ) (f:Fin k→ ℕ) :
  Zlq (Fin.cons a f:Fin (k+1)→ ℕ)=(1/2:ℝ)^(a+1)* Zlq f:=by
 rw [Zlq,Zlq,Zil,List.sum_cons,pow_add]
theorem Zos (n:ℕ):∀ k x,Zr0 n k x =
      ∑' f:Fin k→ ℕ,(Zlq f:ℂ)* ψ3 n (-(x* Zmz n (Zqr f)))
    | 0,x=>by
      rw [tsum_fintype (L:=.unconditional _)]
      simp [Zr0,Zlq,Zqr,Zmz]
    | k+1,x=>by
      set G:(Fin (k+1)→ ℕ)→ ℂ :=
       fun f=>(Zlq f:ℂ)* ψ3 n (-(x* Zmz n (Zqr f))) with hG
      have hGs:Summable G :=
       (Zbi (fun f=>ψ3 n (-(x* Zmz n (Zqr f))))
        (fun _=>(Zph _ _).le)).of_norm
      have qov:Summable (G∘(Fin.consEquiv fun _=>ℕ)) :=
       (Equiv.summable_iff (Fin.consEquiv fun _=>ℕ)).mpr hGs
      show Zr0 n (k+1) x=∑' f,G f
      rw [show (∑' f,G f)=∑' c,(G∘(Fin.consEquiv fun _=>ℕ)) c from
       ((Fin.consEquiv fun _=>ℕ).tsum_eq G).symm,qov.tsum_prod]
      simp only [Zr0]
      congr 1; funext a
      rw [Zos n k]
      rw [← tsum_mul_left]
      congr 1; funext f
      have e1:(Fin.consEquiv fun _=>ℕ) (a,f)=(Fin.cons a f:Fin (k+1)→ ℕ):=rfl
      simp only [Function.comp_apply,e1,G,Zil,Zd4,Zmz]
      have e2 : -(x*(Zst n^(a+1)*(1+3* Zmz n (Zqr f)))) =
        -(x* Zst n^(a+1)) + -(3* x* Zst n^(a+1)* Zmz n (Zqr f)):=by ring
      rw [e2,AddChar.map_add_eq_mul]
      push_cast
      ring
def Zo5 (n:ℕ):(Fin n→ ℕ) ≃ (Fin n→ ℕ) where
 toFun f:=fun i=>f i.rev
 invFun f:=fun i=>f i.rev
 left_inv f:=by funext i; simp
 right_inv f:=by funext i; simp
lemma Zjp {n:ℕ} (f:Fin n→ ℕ):Zqr (Zo5 n f)=(Zqr f).reverse:=by
 apply List.ext_getElem
 · simp [Zqr]
 · intro i h1 h2
   simp only [Zqr,Zo5,Equiv.coe_fn_mk,List.getElem_ofFn,List.getElem_reverse,
      List.length_ofFn]
   congr 2
   ext; simp [Fin.rev]; omega
lemma Zfv {n:ℕ} (f:Fin n→ ℕ):Zlq (Zo5 n f)= Zlq f:=by
 rw [Zlq,Zlq,Zjp,List.sum_reverse]
theorem Zbz (n:ℕ) (ξ:ZMod (3^ n)):Zmn n ξ= Zr0 n n ξ:=by
 rw [Zh4,Zos,← (Zo5 n).tsum_eq]
 congr 1; funext f
 rw [Zfv,Zjp,Zaa,List.reverse_reverse]
lemma Zb (F:ℕ× ℕ→ ℂ) (hF:Summable F) :
  ∑' p,F p=∑' s:ℕ,∑ p∈ antidiagonal s,F p:=by
 have hF':Summable (F∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) :=
  (Equiv.summable_iff _).mpr hF
 rw [show (∑' p,F p)=∑' c,(F∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) c from
  (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F).symm,
  hF'.tsum_sigma' (fun s=>(hasSum_fintype _).summable)]
 congr 1; funext s
 rw [← Finset.sum_finset_coe,← tsum_fintype (L:=.unconditional _)]
 rfl
theorem Zfj (n m:ℕ) (x:ZMod (3^ n)) :
  Zr0 n (m+2) x=∑' s:ℕ,(((1/2:ℝ)^(s+2):ℝ):ℂ) *
     (∑ p∈ antidiagonal s,ψ3 n (-(x* Zst n^(p.1+1)+3* x* Zst n^(s+2)))) *
     Zr0 n m (9* x* Zst n^(s+2)):=by
 set F:ℕ× ℕ→ ℂ:=fun p=>(((1/2:ℝ)^(p.1+ p.2+2):ℝ):ℂ) *
     ψ3 n (-(x* Zst n^(p.1+1)+3* x* Zst n^(p.1+ p.2+2))) *
     Zr0 n m (9* x* Zst n^(p.1+ p.2+2)) with hF
 have hFb:∀ p:ℕ× ℕ,‖F p‖≤(1/2:ℝ)^(p.1+1)*(1/2:ℝ)^(p.2+1):=by
  intro p
  have:=Zaw (p.1+ p.2+2)
     (ψ3 n (-(x* Zst n^(p.1+1)+3* x* Zst n^(p.1+ p.2+2))))
     (Zr0 n m (9* x* Zst n^(p.1+ p.2+2))) (Zph n _).le (Zcs n m _)
  calc ‖F p‖≤(1/2:ℝ)^(p.1+ p.2+2):=this
     _= _:=by rw [← pow_add]; ring_nf
 have qam:Summable fun p:ℕ× ℕ=>(1/2:ℝ)^(p.1+1)*(1/2:ℝ)^(p.2+1) :=
  Summable.mul_of_nonneg (f:=fun a:ℕ=>(1/2:ℝ)^(a+1))
     (g:=fun a:ℕ=>(1/2:ℝ)^(a+1)) Zz Zz
     (fun _=>by positivity) (fun _=>by positivity)
 have hFs:Summable F:=(Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hFb qam).of_norm
 have step1:Zr0 n (m+2) x=∑' p,F p:=by
  rw [hFs.tsum_prod]
  simp only [Zr0]
  congr 1; funext a
  rw [← tsum_mul_left]
  congr 1; funext b
  simp only [F]
  have e1:3*(3* x* Zst n^(a+1))* Zst n^(b+1)=9* x* Zst n^(a+ b+2):=by
     ring
  have e2 : -(3* x* Zst n^(a+1)* Zst n^(b+1)) =
        -(3* x* Zst n^(a+ b+2)):=by ring
  have e3 : -(x* Zst n^(a+1)+3* x* Zst n^(a+ b+2)) =
        -(x* Zst n^(a+1)) + -(3* x* Zst n^(a+ b+2)):=by ring
  rw [e1,e2,e3,AddChar.map_add_eq_mul]
  have e4:(1/2:ℝ)^(a+ b+2)=(1/2:ℝ)^(a+1)*(1/2:ℝ)^(b+1):=by
     rw [← pow_add]; ring_nf
  rw [e4]
  push_cast
  ring
 rw [step1,Zb F hFs]
 congr 1; funext s
 rw [Finset.mul_sum,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro p hp
 rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
 simp only [F,hp]
noncomputable def nd (t:ℝ):ℝ := |t- round t|
lemma Zmk (t:ℝ):0≤ nd t:=abs_nonneg _
def Zqk (n:ℕ) (ε:ℝ) (y:ZMod (3^ n)):Prop:=ε < nd ((y.val:ℝ)/3^ n)
lemma Zfu (n:ℕ) (y:ZMod (3^ n)) :
  ψ3 n (-y)= Complex.exp (((-2* Real.pi *
      ((y.val:ℝ)/3^ n- round ((y.val:ℝ)/3^ n)):ℝ):ℂ)* Complex.I):=by
 have hy : -y=(((-(y.val:ℤ)):ℤ):ZMod (3^ n)):=by
  push_cast; rw [ZMod.natCast_zmod_val]
 rw [hy,ψ3,ZMod.stdAddChar_coe]
 set t:ℝ:=(y.val:ℝ)/3^ n
 set r:ℤ:=round t
 have h3:(3:ℂ)^ n≠0:=pow_ne_zero _ (by norm_num)
 have key:2* Real.pi* Complex.I*((-(y.val:ℤ):ℤ):ℂ)/((3^ n:ℕ):ℂ) =
      (((-2* Real.pi*(t- r)):ℝ):ℂ)* Complex.I+(-r:ℤ)*(2* Real.pi* Complex.I):=by
  simp only [t]
  push_cast
  field_simp
  ring
 rw [key,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
lemma Za2 {n:ℕ} {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100) (y:ZMod (3^ n))
  (hy:Zqk n ε y):‖ψ3 n (-y)+1‖≤2* Real.exp (-ε^3):=by
 rw [Zfu]
 set θ:ℝ:=(y.val:ℝ)/3^ n- round ((y.val:ℝ)/3^ n)
 have h:=Zh2 (θ:=θ) qb hε1 hy (abs_sub_round _)
 have e:Complex.exp (((-2* Real.pi* θ:ℝ):ℂ)* Complex.I)+1 =
      2*((1+ Complex.exp (((-2* Real.pi* θ:ℝ):ℂ)* Complex.I))/2):=by ring
 rw [e,norm_mul]
 simp only [Complex.norm_ofNat]
 linarith
noncomputable def Zp4 (c:ℕ):ℝ:=((c:ℝ)+1)*(1/2)^(c+2)
lemma Zfi (c:ℕ):0≤ Zp4 c:=by unfold Zp4; positivity
lemma Zfr:HasSum Zp4 1:=by
 have h1:=hasSum_coe_mul_geometric_of_norm_lt_one (𝕜:=ℝ) (r:=1/2) (by norm_num)
 have h2:=hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
 have h3:=(h1.add h2).mul_left (1/4)
 have e:Zp4= fun i:ℕ=>1/4*((i:ℝ)*(1/2)^ i+(1/2)^ i):=by
  funext c; unfold Zp4; rw [pow_add]; ring
 have e2:(1/4:ℝ)*(1/2/(1-1/2)^2+(1-1/2)⁻¹)=1:=by norm_num
 rw [e2] at h3
 rw [e]; exact h3
lemma Zdj:Summable Zp4:=Zfr.summable
open Classical in
noncomputable def Zj8 (n:ℕ) (ε:ℝ) (x:ZMod (3^ n)) (c:ℕ):ℝ :=
 if c=1∧ Zqk n ε (2* x* Zst n^3) then Real.exp (-ε^3) else 1
lemma Zbv (n:ℕ) (ε:ℝ) (x:ZMod (3^ n)) (c:ℕ) :
  0≤ Zj8 n ε x c:=by
 unfold Zj8; split_ifs <;> positivity
lemma Zb1 (n:ℕ) {ε:ℝ} (hε:0≤ ε) (x:ZMod (3^ n)) (c:ℕ) :
  Zj8 n ε x c≤1:=by
 unfold Zj8; split_ifs
 · rw [Real.exp_le_one_iff]; have:=pow_nonneg hε 3; linarith
 · exact le_rfl
noncomputable def Zrd (n:ℕ) (ε:ℝ):ℕ→ ZMod (3^ n)→ ℝ
 | 0,_=>1
 | k+1,x=>∑' c:ℕ,Zp4 c* Zj8 n ε x c* Zrd n ε k (9* x* Zst n^(c+2))
lemma Za0 (n:ℕ) {ε:ℝ} (hε:0≤ ε) :
     ∀ k x,0≤ Zrd n ε k x∧ Zrd n ε k x≤1
   | 0,x=>by simp [Zrd]
   | k+1,x=>by
     simp only [Zrd]
     have hb:∀ c,0≤ Zp4 c* Zj8 n ε x c* Zrd n ε k (9* x* Zst n^(c+2)) ∧
       Zp4 c* Zj8 n ε x c* Zrd n ε k (9* x* Zst n^(c+2))≤ Zp4 c:=by
      intro c
      obtain ⟨h0,h1⟩:=Za0 n hε k (9* x* Zst n^(c+2))
      have w0:=Zbv n ε x c
      have w1:=Zb1 n hε x c
      have p0:=Zfi c
      refine ⟨by positivity,?_⟩
      calc _≤ Zp4 c*1*1:=by gcongr
       _= _:=by ring
     have hs:=Summable.of_nonneg_of_le (fun c=>(hb c).1) (fun c=>(hb c).2) Zdj
     refine ⟨tsum_nonneg fun c=>(hb c).1,?_⟩
     calc _≤∑' c,Zp4 c:=hs.tsum_le_tsum (fun c=>(hb c).2) Zdj
      _=1:=Zfr.tsum_eq
lemma Zaq (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (x : ZMod (3 ^ n))
    (g:ℕ→ ℝ) (qa:∀ c,0≤ g c) (hg1:∀ c,g c≤1) :
    Summable fun c=>Zp4 c* Zj8 n ε x c* g c :=
 Summable.of_nonneg_of_le
    (fun c=>mul_nonneg (mul_nonneg (Zfi c) (Zbv n ε x c)) (qa c))
    (fun c => by
      have:=Zb1 n hε x c
      have:=Zfi c
      have:=Zbv n ε x c
      calc Zp4 c * Zj8 n ε x c * g c ≤ Zp4 c * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by assumption) (by assumption)) (hg1 c) (qa c)
              (by positivity)
       _= Zp4 c:=by ring)
    Zdj
lemma Zg9 {n:ℕ} {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100) (x:ZMod (3^ n))
   (s:ℕ) :
   ‖∑ p∈ antidiagonal s,ψ3 n (-(x* Zst n^(p.1+1)+3* x* Zst n^(s+2)))‖ ≤
      ((s:ℝ)+1)* Zj8 n ε x s:=by
 unfold Zj8
 split_ifs with hw
 · obtain ⟨rfl,hw⟩:=hw
   have hh:=Zhy n
   have e:∑ p∈ antidiagonal 1,ψ3 n (-(x* Zst n^(p.1+1)+3* x* Zst n^(1+2))) =
       ψ3 n (-(5* x* Zst n^3))*(ψ3 n (-(2* x* Zst n^3))+1):=by
      rw [Finset.Nat.antidiagonal_succ]
      simp only [Finset.Nat.antidiagonal_zero,Finset.map_singleton,Finset.sum_cons,
       Finset.sum_singleton]
      simp only [Function.Embedding.coe_prodMap,Function.Embedding.coeFn_mk,Prod.map,
       Nat.succ_eq_add_one,zero_add,id]
      have e1 : -(x* Zst n^(0+1)+3* x* Zst n^(1+2)) =
          -(5* x* Zst n^3) + -(2* x* Zst n^3):=by
       linear_combination (x* Zst n*(2* Zst n+1))* hh
      have e2 : -(x* Zst n^(1+1)+3* x* Zst n^(1+2)) = -(5* x* Zst n^3):=by
       linear_combination (x* Zst n^2)* hh
      rw [e1,e2,AddChar.map_add_eq_mul]
      ring
   rw [e,norm_mul,Zph,one_mul]
   have:=Za2 qb hε1 _ hw
   push_cast
   linarith
 · calc _≤∑ p∈ antidiagonal s,
          ‖ψ3 n (-(x* Zst n^(p.1+1)+3* x* Zst n^(s+2)))‖:=norm_sum_le _ _
      _=∑ p∈ antidiagonal s,(1:ℝ):=by simp_rw [Zph]
      _=((s:ℝ)+1)*1:=by simp [Finset.Nat.card_antidiagonal]
theorem Zf7 {n:ℕ} {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100) :
    ∀ m x,‖Zr0 n m x‖≤ Zrd n ε (m/2) x
  | 0,x=>by simp [Zr0,Zrd]
  | 1,x=>by simpa [Zrd] using Zcs n 1 x
  | m + 2, x => by
    rw [Zfj,show (m+2)/2= m/2+1 by omega]
    simp only [Zrd]
    have hε:0≤ ε:=qb.le
    set g:ℕ→ ℝ:=fun c=>Zrd n ε (m/2) (9* x* Zst n^(c+2))
    have hb : ∀ s : ℕ, ‖(((1 / 2 : ℝ) ^ (s + 2) : ℝ) : ℂ) *
        (∑ p∈ antidiagonal s,ψ3 n (-(x* Zst n^(p.1+1)+3* x* Zst n^(s+2)))) *
        Zr0 n m (9* x* Zst n^(s+2))‖≤ Zp4 s* Zj8 n ε x s* g s:=by
      intro s
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have h1:=Zg9 qb hε1 x s
      have h2:=Zf7 qb hε1 m (9* x* Zst n^(s+2))
      have h3:=Zbv n ε x s
      calc (1 / 2 : ℝ) ^ (s + 2) * ‖∑ p ∈ antidiagonal s,
            ψ3 n (-(x* Zst n^(p.1+1)+3* x* Zst n^(s+2)))‖ *
            ‖Zr0 n m (9* x* Zst n^(s+2))‖ ≤
            (1/2:ℝ)^(s+2)*(((s:ℝ)+1)* Zj8 n ε x s)* g s:=by
            gcongr
        _= _:=by unfold Zp4; ring
    have hg:=Zaq n hε x g
      (fun c=>(Za0 n hε _ _).1) (fun c=>(Za0 n hε _ _).2)
    have hs:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hb hg
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hg)
def Zre:Prop :=
  ∃ ε:ℝ,0 < ε∧ ε≤1/100∧∀ A:ℝ,0 < A→∃ C:ℝ,∀ n:ℕ,1≤ n →
    ∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val)→ Zrd n ε (n/2) ξ≤ C*(n:ℝ)^(-A)
theorem Zcu (h:Zre):Zp0:=by
 obtain ⟨ε,qb,hε1,hA⟩:=h
 intro A hA0
 obtain ⟨C,hC⟩:=hA A hA0
 refine ⟨C,fun n hn ξ hξ=>?_⟩
 rw [Zbz]
 exact (Zf7 qb hε1 n ξ).trans (hC n hn ξ hξ)
end TaoCollatz
end Tao_Sec7Reduce

section Tao_Sec7Q
open Finset
namespace TaoCollatz
noncomputable def u2 (n:ℕ):(ZMod (3^ n))ˣ:=(Zls n).unit
lemma Zrh (n:ℕ):((u2 n:(ZMod (3^ n))ˣ):ZMod (3^ n))=2:=IsUnit.unit_spec _
lemma Zl0 (n:ℕ):Zst n=((u2 n^(-1:ℤ):(ZMod (3^ n))ˣ):ZMod (3^ n)):=by
 apply ZMod.inv_eq_of_mul_eq_one
 rw [← Zrh n,← Units.val_mul,zpow_neg_one,mul_inv_cancel,Units.val_one]
lemma Zky (n k:ℕ) :
  Zst n^ k=((u2 n^(-(k:ℤ)):(ZMod (3^ n))ˣ):ZMod (3^ n)):=by
 rw [Zl0,← Units.val_pow_eq_pow_val,← zpow_natCast,← zpow_mul]
 congr 2; ring
lemma Zmi (n:ℕ):(2:ZMod (3^ n))=((u2 n^(1:ℤ):(ZMod (3^ n))ˣ):ZMod (3^ n)):=by
 rw [zpow_one,Zrh]
noncomputable def xPt (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ZMod (3^ n) :=
 ξ*9^ j*((u2 n^(-l):(ZMod (3^ n))ˣ):ZMod (3^ n))
noncomputable def yPt (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ZMod (3^ n) :=
 ξ*9^(j-1)*((u2 n^(1- l):(ZMod (3^ n))ˣ):ZMod (3^ n))
def Zql (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):Prop :=
 1≤ j∧ j≤ n/2∧ Zqk n ε (yPt n ξ j l)
lemma Zih (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
   2* xPt n ξ j l* Zst n^3= yPt n ξ (j+1) (l+3):=by
  rw [xPt,yPt,Zky,Zmi,Nat.add_sub_cancel]
  have : ((u2 n ^ (1 : ℤ) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) * (ξ * 9 ^ j *
      ((u2 n^(-l):(ZMod (3^ n))ˣ):ZMod (3^ n))) *
      ((u2 n^(-((3:ℕ):ℤ)):(ZMod (3^ n))ˣ):ZMod (3^ n)) =
      ξ * 9 ^ j * ((u2 n ^ (1 : ℤ) * u2 n ^ (-l) * u2 n ^ (-((3 : ℕ) : ℤ)) :
        (ZMod (3^ n))ˣ):ZMod (3^ n)):=by
   push_cast; ring
  rw [this,← zpow_add,← zpow_add]
  congr 3; push_cast; ring
lemma Zf8 (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) (c : ℕ) :
   9* xPt n ξ j l* Zst n^(c+2)= xPt n ξ (j+1) (l+((c+2:ℕ):ℤ)):=by
  rw [xPt,xPt,Zky,pow_succ]
  have : 9 * (ξ * 9 ^ j * ((u2 n ^ (-l) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))) *
      ((u2 n^(-((c+2:ℕ):ℤ)):(ZMod (3^ n))ˣ):ZMod (3^ n)) =
      ξ * (9 ^ j * 9) * ((u2 n ^ (-l) * u2 n ^ (-((c + 2 : ℕ) : ℤ)) :
        (ZMod (3^ n))ˣ):ZMod (3^ n)):=by
   push_cast; ring
  rw [this,← zpow_add]
  congr 3; ring
noncomputable def Phi (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 Zrd n ε (n/2- j) (xPt n ξ j l)
open Classical in
noncomputable def Qf (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 (if Zql n ε ξ j l then Real.exp (-ε^3) else 1)* Phi n ε ξ j l
lemma Zoy (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):Phi n ε ξ 0 0= Zrd n ε (n/2) ξ:=by
 simp [Phi,xPt]
lemma Zm7 {n:ℕ} (ε:ℝ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:n/2≤ j) (l:ℤ) :
  Phi n ε ξ j l=1:=by
 rw [Phi,Nat.sub_eq_zero_of_le hj,Zrd]
open Classical in
lemma Zpj {n:ℕ} (ε:ℝ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:j < n/2) (l:ℤ) :
  Phi n ε ξ j l=∑' c:ℕ,Zp4 c *
      (if c=1∧ Zql n ε ξ (j+1) (l+3) then Real.exp (-ε^3) else 1) *
      Phi n ε ξ (j+1) (l+((c+2:ℕ):ℤ)):=by
 rw [Phi,show n/2- j=(n/2-(j+1))+1 by omega,Zrd]
 congr 1; funext c
 rw [Zf8,← Phi]
 congr 2
 unfold Zj8
 rw [Zih]
 have hw:Zql n ε ξ (j+1) (l+3)↔ Zqk n ε (yPt n ξ (j+1) (l+3)) :=
  ⟨fun h=>h.2.2,fun h=>⟨by omega,by omega,h⟩⟩
 simp only [hw]
lemma Zce (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  0≤ Phi n ε ξ j l∧ Phi n ε ξ j l≤1 :=
 Za0 n hε _ _
lemma Zc9 (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  0≤ Qf n ε ξ j l∧ Qf n ε ξ j l≤1:=by
 obtain ⟨h0,h1⟩:=Zce n hε ξ j l
 unfold Qf
 have he:Real.exp (-ε^3)≤1:=by
  rw [Real.exp_le_one_iff]; have:=pow_nonneg hε 3; linarith
 split_ifs
 · exact ⟨by positivity,by nlinarith [Real.exp_pos (-ε^3)]⟩
 · simp [h0,h1]
noncomputable def mw (n j:ℕ):ℝ:=max (((n/2:ℕ):ℝ)- j) 1
lemma Zmu (n j:ℕ):1≤ mw n j:=le_max_right _ _
lemma Zqw (n j:ℕ):0 < mw n j:=lt_of_lt_of_le one_pos (Zmu n j)
def Zro (ε:ℝ):Prop :=
  ∀ A:ℝ,0 < A→∃ C:ℝ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ (j:ℕ),1≤ j→∀ l:ℤ,Qf n ε ξ j l≤ C* mw n j^(-A)
lemma Zir:Real.exp (1/6)≤6/5:=by
 have h:=Real.add_one_le_exp (-(1/6:ℝ))
 have hp:=Real.exp_pos (1/6:ℝ)
 have e:Real.exp (-(1/6:ℝ))* Real.exp (1/6)=1:=by
  rw [← Real.exp_add]; simp
 nlinarith
lemma Zgt {A x:ℝ} (hA:0 < A) (hx:6* A≤ x) :
  (x+1)^ A≤6/5* x^ A:=by
 have qu:0 < x:=by linarith
 have h1:(x+1)^ A= x^ A*(1+1/ x)^ A:=by
  rw [← Real.mul_rpow qu.le (by positivity)]; congr 1; field_simp
 have h2:(1+1/ x)^ A≤ Real.exp (1/ x)^ A:=by
  apply Real.rpow_le_rpow (by positivity) _ hA.le
  have:=Real.add_one_le_exp (1/ x); linarith
 have h3:Real.exp (1/ x)^ A≤ Real.exp (1/6):=by
  rw [← Real.exp_mul,Real.exp_le_exp]
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ qu (by norm_num)]
  linarith
 rw [h1]
 have:=Real.rpow_pos_of_pos qu A
 nlinarith [Zir]
lemma Zjw {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (ξ : ZMod (3 ^ n)) {A C : ℝ} (hA : 0 < A)
    (hC:1≤ C) (hQ:∀ j:ℕ,1≤ j→∀ l:ℤ,Qf n ε ξ j l≤ C* mw n j^(-A)) :
    ∀ k : ℕ, ∀ j : ℕ, n / 2 - j = k → ∀ l : ℤ,
      Phi n ε ξ j l≤ max (3* C) ((6* A+1)^ A)* mw n j^(-A):=by
  set D:=max (3* C) ((6* A+1)^ A) with hD
  have hD3:3* C≤ D:=le_max_left _ _
  have hDx:(6* A+1)^ A≤ D:=le_max_right _ _
  intro k
  induction k with
  | zero =>
    intro j hj l
    have qp:n/2≤ j:=by omega
    rw [Zm7 ε ξ qp l]
    have:mw n j=1:=by
      unfold mw; apply max_eq_right
      have:((n/2:ℕ):ℝ)≤ j:=by exact_mod_cast qp
      linarith
    rw [this,Real.one_rpow]; linarith
  | succ k ih =>
    intro j hj l
    have hjN:j < n/2:=by omega
    have hmw:mw n j=((n/2:ℕ):ℝ)- j:=by
      unfold mw; apply max_eq_left
      have:((j+1:ℕ):ℝ)≤((n/2:ℕ):ℝ):=by exact_mod_cast hjN
      push_cast at this; linarith
    have qd:=Zqw n j
    have qfa:=Zqw n (j+1)
    by_cases q3:mw n j≤6* A+1
    ·
      have h1:=(Zce n hε ξ j l).2
      have h2:(mw n j)^ A≤(6* A+1)^ A:=Real.rpow_le_rpow qd.le q3 hA.le
      rw [Real.rpow_neg qd.le]
      have h3:0 < mw n j^ A:=Real.rpow_pos_of_pos qd A
      rw [le_mul_inv_iff₀ h3]
      nlinarith
    · push_neg at q3
      have qg9 : mw n (j + 1) = mw n j - 1 := by
        have q9:((j+1:ℕ):ℝ) < ((n/2:ℕ):ℝ):=by
          push_cast; rw [hmw] at q3; linarith [hA]
        have qgw:j+2≤ n/2:=by have:=Nat.cast_lt.mp q9; omega
        have h2:((j+1:ℕ):ℝ)+1≤((n/2:ℕ):ℝ):=by
          have:((j+2:ℕ):ℝ)≤((n/2:ℕ):ℝ):=by exact_mod_cast qgw
          push_cast at this ⊢; linarith
        unfold mw at hmw ⊢
        rw [hmw,max_eq_left (by push_cast at h2 ⊢; linarith)]
        push_cast; ring
      have qpp:=Zpj ε ξ hjN l
      set B:=mw n (j+1)^(-A) with hB
      have qx:0 < B:=Real.rpow_pos_of_pos qfa _
      have hih:∀ l',Phi n ε ξ (j+1) l'≤ D* B:=fun l'=>ih (j+1) (by omega) l'
      open Classical in
      have qj : ∀ c : ℕ, Zp4 c *
          (if c=1∧ Zql n ε ξ (j+1) (l+3) then Real.exp (-ε^3) else 1) *
          Phi n ε ξ (j+1) (l+((c+2:ℕ):ℤ)) ≤
          Zp4 c*(D* B)-(if c=1 then (1/4)*((D- C)* B) else 0):=by
        intro c
        by_cases hc:c=1
        · subst hc
          have hq:=hQ (j+1) (by omega) (l+3)
          have e : (if 1 = 1 ∧ Zql n ε ξ (j + 1) (l + 3) then Real.exp (-ε ^ 3) else 1) *
              Phi n ε ξ (j+1) (l+((1+2:ℕ):ℤ))= Qf n ε ξ (j+1) (l+3):=by
            unfold Qf; push_cast; simp
          rw [mul_assoc,e]
          simp only [if_true]
          have hp:Zp4 1=1/4:=by unfold Zp4; norm_num
          rw [hp]; nlinarith
        · simp only [hc,false_and,if_false,mul_one,sub_zero]
          exact mul_le_mul_of_nonneg_left (hih _) (Zfi c)
      have hs1:Summable fun c:ℕ=>Zp4 c*(D* B):=Zdj.mul_right _
      have hs2:Summable fun c:ℕ=>(if c=1 then (1/4)*((D- C)* B) else 0:ℝ) :=
        summable_of_ne_finset_zero (s:={1}) (fun c hc=>by simp at hc; simp [hc])
      have qg : ∑' c : ℕ, (Zp4 c * (D * B) -
          (if c=1 then (1/4)*((D- C)* B) else 0))= D* B-(1/4)*((D- C)* B):=by
        rw [hs1.tsum_sub hs2,tsum_mul_right,Zfr.tsum_eq,tsum_ite_eq]; ring
      have hsT:Summable fun c:ℕ=>Zp4 c *
          (if c=1∧ Zql n ε ξ (j+1) (l+3) then Real.exp (-ε^3) else 1) *
          Phi n ε ξ (j+1) (l+((c+2:ℕ):ℤ)):=by
        refine Summable.of_nonneg_of_le (fun c=>?_) (fun c=>?_) Zdj
        · have:=(Zce n hε ξ (j+1) (l+((c+2:ℕ):ℤ))).1
          have:=Zfi c
          split_ifs <;> positivity
        · have h1:=(Zce n hε ξ (j+1) (l+((c+2:ℕ):ℤ)))
          have:=Zfi c
          have he:Real.exp (-ε^3)≤1:=by
            rw [Real.exp_le_one_iff]; have:=pow_nonneg hε 3; linarith
          split_ifs
          · nlinarith [Real.exp_pos (-ε^3),mul_le_mul he h1.2 h1.1 zero_le_one]
          · nlinarith
      have qbf:Phi n ε ξ j l≤ D* B-(1/4)*((D- C)* B):=by
        rw [qpp,← qg]
        exact hsT.tsum_le_tsum qj (hs1.sub hs2)
      have hx:6* A≤ mw n (j+1):=by rw [qg9]; linarith
      have hr:=Zgt hA hx
      rw [qg9,sub_add_cancel] at hr
      have hb1:mw n (j+1)^ A > 0:=Real.rpow_pos_of_pos qfa A
      have hb2:mw n j^ A > 0:=Real.rpow_pos_of_pos qd A
      have hBe:B=(mw n (j+1)^ A)⁻¹:=by rw [hB,Real.rpow_neg qfa.le]
      rw [qg9] at hBe hb1
      rw [Real.rpow_neg qd.le]
      have key:(D* B-1/4*((D- C)* B))* mw n j^ A≤ D:=by
        rw [hBe]
        have : (D * ((mw n j - 1) ^ A)⁻¹ - 1 / 4 * ((D - C) * ((mw n j - 1) ^ A)⁻¹)) *
            mw n j^ A =
            (3/4* D+ C/4)*(mw n j^ A/(mw n j-1)^ A):=by
          field_simp; ring
        rw [this]
        have hq:mw n j^ A/(mw n j-1)^ A≤6/5:=by
          rw [div_le_iff₀ hb1]; linarith
        have:0≤3/4* D+ C/4:=by linarith
        nlinarith
      rw [le_mul_inv_iff₀ hb2]
      nlinarith
theorem Zdb {ε : ℝ} (qb : 0 < ε) (hε1 : ε ≤ 1 / 100) (h : Zro ε) : Zre := by
  refine ⟨ε,qb,hε1,fun A hA=>?_⟩
  obtain ⟨C,hC⟩:=h A hA
  set C':=max C 1
  set D:=max (3* C') ((6* A+1)^ A)
  refine ⟨D*4^ A,fun n hn ξ hξ=>?_⟩
  have hQ:∀ j:ℕ,1≤ j→∀ l:ℤ,Qf n ε ξ j l≤ C'* mw n j^(-A):=by
    intro j hj l
    have:=hC n hn ξ hξ j hj l
    have:0≤ mw n j^(-A):=(Real.rpow_pos_of_pos (Zqw n j) _).le
    have:C≤ C':=le_max_left _ _
    nlinarith
  have h0:=Zjw qb.le ξ hA (le_max_right C 1) hQ (n/2) 0 (by omega) 0
  rw [Zoy] at h0
  refine h0.trans ?_
  have hD:0≤ D:=le_trans (by positivity) (le_max_right _ _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hm : (n : ℝ) / 4 ≤ mw n 0 := by
    unfold mw
    simp only [Nat.cast_zero,sub_zero]
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · have:(n:ℝ)≤3:=by exact_mod_cast (by omega:n≤3)
      exact le_trans (by linarith) (le_max_right _ _)
    · have:(n:ℝ)/4≤((n/2:ℕ):ℝ):=by
        have h2:n≤4*(n/2):=by omega
        have:(n:ℝ)≤4*((n/2:ℕ):ℝ):=by exact_mod_cast h2
        linarith
      exact le_trans this (le_max_left _ _)
  calc mw n 0 ^ (-A) ≤ ((n : ℝ) / 4) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hm (by linarith)
    _ = 4 ^ A * (n : ℝ) ^ (-A) := by
        rw [Real.div_rpow hn0.le (by norm_num), Real.rpow_neg hn0.le,
          Real.rpow_neg (by norm_num:(0:ℝ)≤4),div_inv_eq_mul]
        ring
def Zsp (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (A:ℝ) (m:ℕ) (K:ℝ):Prop :=
 ∀ j:ℕ,1≤ j→∀ l:ℤ,((n/2:ℕ):ℝ)- m≤ j→ mw n j^ A* Qf n ε ξ j l≤ K
def Zh7 (ε:ℝ):Prop :=
  ∀ A:ℝ,0 < A→∃ C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m:ℕ,C₀≤ m→ m+1≤ n/2→∀ K:ℝ,Zsp n ε ξ A m K→ Zsp n ε ξ A (m+1) K
theorem Zaf {ε:ℝ} (hε:0≤ ε) (h:Zh7 ε):Zro ε:=by
  intro A hA
  obtain ⟨C₀,hC₀⟩:=h A hA
  set K:ℝ:=max (C₀:ℝ) 1^ A
  refine ⟨K,fun n hn ξ hξ j hj l=>?_⟩
  have base:Zsp n ε ξ A C₀ K:=by
    intro j hj l hjl
    have h1:mw n j≤ max (C₀:ℝ) 1:=by
      unfold mw; apply max_le_max _ le_rfl; linarith
    have h2:mw n j^ A≤ K:=Real.rpow_le_rpow (Zqw n j).le h1 hA.le
    obtain ⟨q0,q1⟩:=Zc9 n hε ξ j l
    have:0≤ mw n j^ A:=(Real.rpow_pos_of_pos (Zqw n j) A).le
    nlinarith
  have step:∀ d:ℕ,Zsp n ε ξ A (C₀+ d) K:=by
    intro d
    induction d with
    | zero=>simpa using base
    | succ d ih =>
      by_cases hd:C₀+ d+1≤ n/2
      · exact hC₀ n hn ξ hξ (C₀+ d) (by omega) hd K ih
      · intro j' qp l' hjl'
        apply ih j' qp l'
        have:((n/2:ℕ):ℝ)≤(C₀+ d:ℕ):=by exact_mod_cast (by omega:n/2≤ C₀+ d)
        have:(0:ℝ)≤ j':=by positivity
        push_cast at *; linarith
  have qa4:=step (n/2) j hj l (by
    have:(0:ℝ)≤ C₀:=by positivity
    have:(0:ℝ)≤ j:=by positivity
    push_cast; try linarith)
  have hp:0 < mw n j^ A:=Real.rpow_pos_of_pos (Zqw n j) A
  rw [Real.rpow_neg (Zqw n j).le,← div_eq_mul_inv,le_div_iff₀ hp]
  linarith
theorem Zu {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100)
  (h:Zh7 ε):Zp0 :=
 Zcu (Zdb qb hε1 (Zaf qb.le h))
theorem Za {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100)
  (h5:Zdx) (h78:Zh7 ε):TaoTheorem :=
 Zf h5 (Zu qb hε1 h78)
end TaoCollatz
end Tao_Sec7Q

section Tao_Sec7Black
open Finset
namespace TaoCollatz
lemma Zgi (t:ℝ) (z:ℤ):nd t ≤ |t- z| := round_le t z
lemma Zk1 (t:ℝ) (m:ℤ):nd (t+ m)= nd t:=by
 unfold nd; rw [round_add_intCast]; push_cast; ring_nf
lemma Zlh (t:ℝ) (m:ℤ):nd (t- m)= nd t:=by
 have:=Zk1 t (-m); push_cast at this; rwa [← sub_eq_add_neg] at this
lemma Zn5 (t:ℝ):nd t ≤ |t| := by
 have:=round_le t 0; simpa [nd] using this
lemma Zmj {t:ℝ} (h : |t| ≤ 1/2):nd t = |t| := by
 apply le_antisymm (Zn5 t)
 unfold nd
 by_cases h0:round t=0
 · simp [h0]
 · have hr:(1:ℝ) ≤ |(round t:ℝ)| := by
      have:(1:ℤ) ≤ |round t| := Int.one_le_abs h0
      exact_mod_cast this
   have:=abs_sub_abs_le_abs_sub (round t:ℝ) t
   rw [abs_sub_comm] at this
   linarith
lemma Zm5 (a b:ℝ):nd (a- b)≤ nd a+ nd b:=by
 have:=Zgi (a- b) (round a- round b)
 push_cast at this
 calc nd (a- b) ≤ |a- b-(round a- round b)| := this
  _ = |(a- round a)-(b- round b)| := by ring_nf
  _≤ _:=abs_sub _ _
lemma Zgh (K:ℕ) (t:ℝ):nd (K* t)≤ K* nd t:=by
 have:=Zgi (K* t) (K* round t)
 push_cast at this
 calc _ ≤ |K* t- K* round t| := this
  _= K* nd t:=by rw [← mul_sub,abs_mul,Nat.abs_cast]; rfl
lemma Zga {K:ℕ} {t:ℝ} (h:K* nd t≤1/2):nd (K* t)= K* nd t:=by
 have e:nd (K* t)= nd (K*(t- round t)):=by
  rw [mul_sub,show (K:ℝ)* round t=((K* round t:ℤ):ℝ) by push_cast; ring,Zlh]
 rw [e,Zmj,abs_mul,Nat.abs_cast]
 · rfl
 · rw [abs_mul,Nat.abs_cast]; exact h
noncomputable def tv (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 ((yPt n ξ j l).val:ℝ)/3^ n
noncomputable def nb (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ:=nd (tv n ξ j l)
def Blk (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):Prop :=
 1≤ j∧ j≤ n/2∧ nb n ξ j l≤ ε
lemma Zjo {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} {j:ℕ} {l:ℤ} :
  Zql n ε ξ j l↔1≤ j∧ j≤ n/2∧¬ Blk n ε ξ j l:=by
 unfold Zql Blk Zqk nb tv
 constructor
 · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,fun h=>by linarith [h.2.2]⟩
 · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,by push_neg at h3; exact h3 h1 h2⟩
lemma Zbq (n K:ℕ) (y:ZMod (3^ n)) :
  ∃ m:ℤ,((((K:ZMod (3^ n))* y).val:ℝ)/3^ n)= K*((y.val:ℝ)/3^ n)- m:=by
 have e:(K:ZMod (3^ n))* y=((K* y.val:ℕ):ZMod (3^ n)):=by
  push_cast; rw [ZMod.natCast_zmod_val]
 refine ⟨((K* y.val/3^ n:ℕ):ℤ),?_⟩
 rw [e,ZMod.val_natCast,Int.cast_natCast]
 have h:=Nat.mod_add_div (K* y.val) (3^ n)
 have hc:(((K* y.val)%3^ n:ℕ):ℝ)+(3:ℝ)^ n*(((K* y.val)/3^ n:ℕ):ℝ) =
      (K:ℝ)* y.val:=by exact_mod_cast h
 generalize (((K* y.val)/3^ n:ℕ):ℝ)= q at hc ⊢
 generalize (((K* y.val)%3^ n:ℕ):ℝ)= r at hc ⊢
 have h3:(3:ℝ)^ n≠0:=by positivity
 field_simp
 linarith
lemma Zn7 (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ) :
  yPt n ξ (j+ a) (l- b)=((9^ a*2^ b:ℕ):ZMod (3^ n))* yPt n ξ j l:=by
 rw [yPt,yPt,show j+ a-1=(j-1)+ a by omega,pow_add,
  show (1-(l- b):ℤ)=(1- l)+(b:ℤ) by ring,zpow_add,Units.val_mul,zpow_natCast,
  Units.val_pow_eq_pow_val,Zrh]
 push_cast; ring
lemma Zow (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ) :
  ∃ m:ℤ,tv n ξ (j+ a) (l- b)=((9^ a*2^ b:ℕ):ℝ)* tv n ξ j l- m:=by
 unfold tv; rw [Zn7 n ξ hj]; exact Zbq _ _ _
lemma Zol (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ) :
  nb n ξ (j+ a) (l- b)= nd (((9^ a*2^ b:ℕ):ℝ)* tv n ξ j l):=by
 obtain ⟨m,hm⟩:=Zow n ξ hj a b l
 rw [nb,hm,Zlh]
lemma Zji (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ) :
  nb n ξ (j+ a) (l- b)≤((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l:=by
 rw [Zol n ξ hj]; exact Zgh _ _
lemma Zjs (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ)
  (h:((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l≤1/2) :
  nb n ξ (j+ a) (l- b)=((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l:=by
 rw [Zol n ξ hj]; exact Zga h
lemma Zny (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):0≤ nb n ξ j l:=Zmk _
lemma Zmp (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (l:ℤ) :
  nb n ξ j l≤ nb n ξ (j+1) l+4* nb n ξ j (l-1):=by
 obtain ⟨m1,h1⟩:=Zow n ξ hj 1 0 l
 obtain ⟨m2,h2⟩:=Zow n ξ hj 0 1 l
 simp only [add_zero,Nat.cast_zero,Nat.cast_one,sub_zero,pow_zero,pow_one,mul_one,
  one_mul] at h1 h2
 have e:tv n ξ j l= tv n ξ (j+1) l-4* tv n ξ j (l-1)+((m1-4* m2:ℤ):ℝ):=by
  rw [h1,h2]; push_cast; ring
 have h4:nd (4* tv n ξ j (l-1))≤4* nb n ξ j (l-1):=by
  have:=Zgh 4 (tv n ξ j (l-1)); push_cast at this; exact this
 rw [nb,e,Zk1]
 exact (Zm5 _ _).trans (by unfold nb at h4 ⊢; linarith)
lemma Zo1 {n:ℕ} (hn:1≤ n) {ξ:ZMod (3^ n)} (hξ:¬ 3∣ ξ.val) {j:ℕ} (hj:1≤ j)
    (hj2:2* j≤ n+1) (l:ℤ):1/3≤(3:ℝ)^(n+1-2* j)* nb n ξ j l:=by
  set K:=3^(n+1-2* j)
  have qh:=Zgh K (tv n ξ j l)
  set u:ZMod (3^ n):=ξ*((u2 n^(1- l):(ZMod (3^ n))ˣ):ZMod (3^ n))
  have hu:IsUnit u:=by
    have hξu:IsUnit ξ:=by
      have:=Zg (e:=n) hξ
      rwa [ZMod.natCast_zmod_val] at this
    exact hξu.mul (Units.isUnit _)
  have hKy:(K:ZMod (3^ n))* yPt n ξ j l=((3^(n-1)* u.val:ℕ):ZMod (3^ n)):=by
    rw [yPt]; simp only [K]; push_cast; rw [ZMod.natCast_zmod_val]
    have:(3:ZMod (3^ n))^(n+1-2* j)*9^(j-1)=3^(n-1):=by
      rw [show (9:ZMod (3^ n))=3^2 by norm_num,← pow_mul,← pow_add]
      congr 1; omega
    linear_combination (ξ*((u2 n^(1- l):(ZMod (3^ n))ˣ):ZMod (3^ n)))* this
  have qb2:((K:ZMod (3^ n))* yPt n ξ j l).val=3^(n-1)*(u.val%3):=by
    rw [hKy,ZMod.val_natCast]
    have h33:3^(n-1)*3=3^ n:=by rw [← pow_succ]; congr 1; omega
    have:=Nat.mul_mod_mul_left (3^(n-1)) u.val 3
    rw [h33] at this
    exact this
  have hr:u.val%3=1∨ u.val%3=2:=by
    have:=Ze hn hu
    omega
  obtain ⟨m,hm⟩:=Zbq n K (yPt n ξ j l)
  have hnd:nd (K* tv n ξ j l)=1/3:=by
    unfold tv
    rw [← Zlh _ m,← hm,qb2]
    have h3:(3:ℝ)^ n=3^(n-1)*3:=by rw [← pow_succ]; congr 1; omega
    rcases hr with h | h
    · rw [h,h3]
      have:((3^(n-1)*1:ℕ):ℝ)/(3^(n-1)*3)=1/3:=by
        push_cast; field_simp
      rw [this,Zmj] <;> norm_num [abs_of_pos]
    · rw [h,h3]
      have:((3^(n-1)*2:ℕ):ℝ)/(3^(n-1)*3)=(-(1/3):ℝ)+((1:ℤ):ℝ):=by
        push_cast; field_simp; ring
      rw [this,Zk1,Zmj] <;> norm_num [abs_of_neg]
  rw [hnd] at qh
  simp only [K] at qh
  push_cast at qh
  exact qh
lemma Zge {n:ℕ} {ξ:ZMod (3^ n)} {ε:ℝ} (hε:0≤ ε) {j:ℕ} (hj:1≤ j)
  {l:ℤ} (hw:nb n ξ j l≤1/100) (hb:nb n ξ (j+1) l≤ ε):nb n ξ j l≤ ε:=by
 have h:=Zjs n ξ hj 1 0 l (by push_cast; linarith)
 simp only [Nat.cast_zero,sub_zero] at h
 push_cast at h
 have:=Zny n ξ j l
 linarith
lemma Zh8 {n:ℕ} {ξ:ZMod (3^ n)} {ε:ℝ} (hε:0≤ ε) {j:ℕ} (hj:1≤ j)
  {l:ℤ} (hw:nb n ξ j l≤1/100) (hb:nb n ξ j (l-1)≤ ε):nb n ξ j l≤ ε:=by
 have h:=Zjs n ξ hj 0 1 l (by push_cast; linarith)
 simp only [add_zero,Nat.cast_one] at h
 push_cast at h
 have:=Zny n ξ j l
 linarith
lemma Zox {n:ℕ} {ξ:ZMod (3^ n)} {j:ℕ} (hj:1≤ j) {l:ℤ}
  (h1:nb n ξ (j+1) l≤1/100) (h2:nb n ξ j (l-1)≤1/100) :
  nb n ξ j l≤1/100:=by
 have h:=Zmp n ξ hj l
 have h9:=Zjs n ξ hj 1 0 l (by push_cast; linarith)
 simp only [Nat.cast_zero,sub_zero] at h9
 push_cast at h9
 have:=Zny n ξ j l
 linarith
lemma Zm4 {n:ℕ} {ξ:ZMod (3^ n)} {j:ℕ} (hj:1≤ j) {l:ℤ}
  (h1:nb n ξ j l≤1/100) (h2:nb n ξ (j+1) (l-1)≤1/100) :
  nb n ξ (j+1) l≤1/100:=by
 have h9:=Zji n ξ hj 1 0 l
 simp only [Nat.cast_zero,sub_zero] at h9
 push_cast at h9
 have h2':=Zjs n ξ (show 1≤ j+1 by omega) 0 1 l (by push_cast; linarith)
 simp only [add_zero,Nat.cast_one] at h2'
 push_cast at h2'
 have:=Zny n ξ (j+1) l
 linarith
end TaoCollatz
end Tao_Sec7Black

section Tao_Sec7Triangle
open Finset
namespace TaoCollatz
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
def InT (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (c q:ℕ× ℤ):Prop :=
 ∃ a b:ℕ,q=(c.1+ a,c.2- b)∧((9^ a*2^ b:ℕ):ℝ)* nb n ξ c.1 c.2≤ ε
structure CornerHyp (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (c:ℕ× ℤ) (j0:ℕ):Prop where
 one_le:1≤ c.1
 le_j0:c.1≤ j0
 j0_le:j0≤ n/2
 blk:∀ j,c.1≤ j→ j≤ j0→ Blk n ε ξ j c.2
 top:¬ Blk n ε ξ j0 (c.2+1)
 left:c.1=1∨¬ Blk n ε ξ (c.1-1) c.2
lemma Zpl {j j':ℕ} {l l':ℤ} (hj:1≤ j) (a b:ℕ) (h1:j'= j+ a)
  (h2:l'= l- b):nb n ξ j' l'≤((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l:=by
 subst h1 h2; exact Zji n ξ hj a b l
lemma Zpn {j j':ℕ} {l l':ℤ} (hj:1≤ j) (a b:ℕ) (h1:j'= j+ a)
  (h2:l'= l- b) (h:((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l≤1/2) :
  nb n ξ j' l'=((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l:=by
 subst h1 h2; exact Zjs n ξ hj a b l h
lemma Zez {x:ℝ} (hx:1≤ x) {a a' ρ:ℕ} (h:a≤ a'+ ρ) :
  x^ a≤ x^ a'* x^ ρ:=by
 rw [← pow_add]; exact pow_le_pow_right₀ hx h
theorem Zmc {c : ℕ × ℤ} {j0 ρ : ℕ} (hc : CornerHyp n ε ξ c j0) (hε : 0 < ε)
    (qi:(18:ℝ)^ ρ* ε≤1/100) {q:ℕ× ℤ} (hq1:1≤ q.1) (hqN:q.1≤ n/2)
    (qgv:¬ InT n ε ξ c q)
    (ql1:∃ q',InT n ε ξ c q' ∧ |(q.1:ℤ)- q'.1| ≤ ρ ∧ |q.2- q'.2| ≤ ρ) :
    ¬ Blk n ε ξ q.1 q.2:=by
  obtain ⟨q',⟨a',b',rfl,hK'⟩,h1,h2⟩:=ql1
  obtain ⟨j,l⟩:=q
  obtain ⟨js,ls⟩:=c
  simp only at h1 h2 hq1 hqN hK' ⊢
  rw [abs_le] at h1 h2
  push_cast at h1 h2
  set ns:=nb n ξ js ls with hns
  have hns0:0≤ ns:=Zny _ _ _ _
  have hjs:1≤ js:=hc.one_le
  have h9ρ:(9:ℝ)^ ρ* ε≤1/100:=by
    have:(9:ℝ)^ ρ≤18^ ρ:=pow_le_pow_left₀ (by norm_num) (by norm_num) ρ
    nlinarith
  have h2ρ:(2:ℝ)^ ρ* ε≤1/100:=by
    have:(2:ℝ)^ ρ≤18^ ρ:=pow_le_pow_left₀ (by norm_num) (by norm_num) ρ
    nlinarith
  have hε1:ε≤1/100:=by
    have:(1:ℝ)≤18^ ρ:=one_le_pow₀ (by norm_num)
    nlinarith
  have h9a':(9:ℝ)^ a'* ns≤ ε:=by
    refine le_trans ?_ hK'; push_cast
    have:(1:ℝ)≤2^ b':=one_le_pow₀ (by norm_num)
    have:0≤(9:ℝ)^ a'* ns:=by positivity
    nlinarith
  have h2b':(2:ℝ)^ b'* ns≤ ε:=by
    refine le_trans ?_ hK'; push_cast
    have:(1:ℝ)≤9^ a':=one_le_pow₀ (by norm_num)
    have:0≤(2:ℝ)^ b'* ns:=by positivity
    nlinarith
  have qgr:∀ j',js≤ j'→ j'≤ j0→ nb n ξ j' ls≤ ε:=fun j' h h'=>(hc.blk j' h h').2.2
  rcases lt_or_ge j js with hjl | hjg
  ·
    rintro ⟨-, -,hB⟩
    have qln:¬ Blk n ε ξ (js-1) ls:=hc.left.resolve_left (by simp only; omega)
    have qa4:nb n ξ (js-1) ls≤1/100→ False:=by
      intro hw
      apply qln
      refine ⟨by omega,by have:=hc.le_j0; have:=hc.j0_le; simp only at *; omega,?_⟩
      refine Zge hε.le (j:=js-1) (by omega) hw ?_
      rw [show js-1+1= js by omega]
      exact qgr js le_rfl hc.le_j0
    have hcρ:js-1- j≤ ρ:=by omega
    have h9c:(9:ℝ)^(js-1- j)≤9^ ρ:=pow_le_pow_right₀ (by norm_num) hcρ
    rcases le_or_gt ls l with hl | hl
    · obtain ⟨d,hd⟩:=Int.eq_ofNat_of_zero_le (show 0≤ l- ls by omega)
      have hdρ:d≤ ρ:=by omega
      apply qa4
      have:=Zpl (ξ:=ξ) (j:=j) (l:=l) (j':=js-1) (l':=ls) hq1 (js-1- j) d
        (by omega) (by omega)
      have h2d:(2:ℝ)^ d≤2^ ρ:=pow_le_pow_right₀ (by norm_num) hdρ
      have qx:=Zny n ξ j l
      push_cast at this
      calc nb n ξ (js-1) ls≤9^(js-1- j)*2^ d* nb n ξ j l:=this
        _≤9^ ρ*2^ ρ* ε:=by gcongr
        _=18^ ρ* ε:=by rw [← mul_pow]; norm_num
        _≤1/100:=qi
    · obtain ⟨e,he⟩:=Int.eq_ofNat_of_zero_le (show 0≤ ls- l by omega)
      have heρ:e≤ b'+ ρ:=by omega
      have hA : nb n ξ (js - 1) l ≤ 1 / 100 := by
        have:=Zpl (ξ:=ξ) (j:=j) (l:=l) (j':=js-1) (l':=l) hq1 (js-1- j) 0
          (by omega) (by simp)
        have qx:=Zny n ξ j l
        push_cast at this
        calc nb n ξ (js-1) l≤9^(js-1- j)*1* nb n ξ j l:=this
          _≤9^ ρ*1* ε:=by gcongr
          _≤1/100:=by linarith
      have qgo : ∀ i : ℕ, i ≤ e → nb n ξ (js - 1) (l + i) ≤ 1 / 100 := by
        intro i
        induction i with
        | zero=>intro _; simpa using hA
        | succ i ih =>
          intro hi
          have qbb:=Zox (ξ:=ξ) (j:=js-1) (l:=l+(i+1:ℕ)) (by omega) ?_ ?_
          · exact qbb
          · rw [show js - 1 + 1 = js by omega]
            have:=Zpl (ξ:=ξ) (j:=js) (l:=ls) (j':=js) (l':=l+(i+1:ℕ)) hjs 0
              (e- i-1) (by simp) (by push_cast; omega)
            push_cast at this
            have h2e:(2:ℝ)^(e- i-1)≤2^ b'*2^ ρ:=Zez (by norm_num)
              (by omega)
            calc _≤1*2^(e- i-1)* ns:=this
              _≤1*(2^ b'*2^ ρ)* ns:=by gcongr
              _=2^ ρ*(2^ b'* ns):=by ring
              _≤2^ ρ* ε:=by gcongr
              _≤1/100:=h2ρ
          · rw [show l+((i+1:ℕ):ℤ)-1= l+(i:ℕ) by push_cast; ring]
            exact ih (by omega)
      apply qa4
      have:=qgo e le_rfl
      rwa [show l+(e:ℤ)= ls by omega] at this
  · rcases le_or_gt l ls with hl | hl
    ·
      obtain ⟨a,rfl⟩:∃ a:ℕ,j= js+ a:=⟨j- js,by omega⟩
      obtain ⟨b,hb⟩:=Int.eq_ofNat_of_zero_le (show 0≤ ls- l by omega)
      have hb':l= ls- b:=by omega
      subst hb'
      have hK:¬ ((9^ a*2^ b:ℕ):ℝ)* ns≤ ε:=fun h=>qgv ⟨a,b,rfl,h⟩
      have qh : ((9 ^ a * 2 ^ b : ℕ) : ℝ) ≤ ((9 ^ a' * 2 ^ b' : ℕ) : ℝ) * 18 ^ ρ := by
        push_cast
        have ha:=Zez (x:=9) (by norm_num) (show a≤ a'+ ρ by omega)
        have hb2:=Zez (x:=2) (by norm_num) (show b≤ b'+ ρ by omega)
        calc (9 : ℝ) ^ a * 2 ^ b ≤ (9 ^ a' * 9 ^ ρ) * (2 ^ b' * 2 ^ ρ) := by gcongr
          _ = 9 ^ a' * 2 ^ b' * 18 ^ ρ := by
            rw [show (18:ℝ)=9*2 by norm_num,mul_pow]; ring
      have q3 : ((9 ^ a * 2 ^ b : ℕ) : ℝ) * ns ≤ 1 / 100 := by
        calc _≤((9^ a'*2^ b':ℕ):ℝ)*18^ ρ* ns:=by gcongr
          _=18^ ρ*(((9^ a'*2^ b':ℕ):ℝ)* ns):=by ring
          _≤18^ ρ* ε:=by gcongr
          _≤1/100:=qi
      rintro ⟨-, -,hB⟩
      rw [Zpn (j:=js) (l:=ls) hjs a b rfl rfl (by linarith)] at hB
      exact hK hB
    ·
      obtain ⟨a,rfl⟩:∃ a:ℕ,j= js+ a:=⟨j- js,by omega⟩
      obtain ⟨d,hd⟩:=Int.eq_ofNat_of_zero_le (show 0≤ l- ls-1 by omega)
      have hd':l= ls+1+ d:=by omega
      subst hd'
      rintro ⟨-, -,hB⟩
      have hdρ:d≤ ρ:=by omega
      have haa:a≤ a'+ ρ:=by omega
      have hW : nb n ξ (js + a) (ls + 1) ≤ 1 / 100 := by
        have:=Zpl (ξ:=ξ) (j:=js+ a) (l:=ls+1+ d) (j':=js+ a) (l':=ls+1)
          (by omega) 0 d (by simp) (by ring)
        push_cast at this
        have h2d:(2:ℝ)^ d≤2^ ρ:=pow_le_pow_right₀ (by norm_num) hdρ
        have:=Zny n ξ (js+ a) (ls+1+ d)
        calc _≤1*2^ d* nb n ξ (js+ a) (ls+1+ d):=by assumption
          _≤1*2^ ρ* ε:=by gcongr
          _≤1/100:=by linarith
      have qha : ∀ j', js ≤ j' → j' < js + a → nb n ξ j' ls ≤ 1 / 100 := by
        intro j' h h'
        have:=Zpl (ξ:=ξ) (j:=js) (l:=ls) (j':=j') (l':=ls) hjs (j'- js) 0
          (by omega) (by simp)
        push_cast at this
        have h9:(9:ℝ)^(j'- js)≤9^ a'*9^ ρ:=Zez (by norm_num) (by omega)
        calc _≤9^(j'- js)*1* ns:=this
          _≤(9^ a'*9^ ρ)*1* ns:=by gcongr
          _=9^ ρ*(9^ a'* ns):=by ring
          _≤9^ ρ* ε:=by gcongr
          _≤1/100:=h9ρ
      have qob : nb n ξ j0 (ls + 1) ≤ 1 / 100 := by
        rcases le_or_gt j0 (js+ a) with hj0 | hj0
        · have qk8:∀ i:ℕ,i≤ js+ a- j0→ nb n ξ (js+ a- i) (ls+1)≤1/100:=by
            intro i
            induction i with
            | zero=>intro _; simpa using hW
            | succ i ih =>
              intro hi
              have hj1:1≤ js+ a-(i+1):=by have:=hc.le_j0; simp only at this; omega
              refine Zox (ξ:=ξ) hj1 ?_ ?_
              · rw [show js+ a-(i+1)+1= js+ a- i by omega]; exact ih (by omega)
              · rw [show ls+1-1= ls by ring]
                exact qha _ (by have:=hc.le_j0; simp only at this; omega) (by omega)
          have:=qk8 (js+ a- j0) le_rfl
          rwa [show js+ a-(js+ a- j0)= j0 by omega] at this
        · have hup : ∀ i : ℕ, i ≤ j0 - (js + a) → nb n ξ (js + a + i) (ls + 1) ≤ 1 / 100 := by
            intro i
            induction i with
            | zero=>intro _; simpa using hW
            | succ i ih =>
              intro hi
              have := Zm4 (ξ := ξ) (j := js + a + i) (l := ls + 1) (by omega) (ih (by omega))
                (by
                  rw [show ls+1-1= ls by ring]
                  exact le_trans (qgr _ (by omega) (by omega)) hε1)
              rwa [show js+ a+ i+1= js+ a+(i+1) by omega] at this
          have:=hup (j0-(js+ a)) le_rfl
          rwa [show js+ a+(j0-(js+ a))= j0 by omega] at this
      apply hc.top
      have hj0:1≤ j0:=le_trans hjs hc.le_j0
      refine ⟨hj0,hc.j0_le,?_⟩
      refine Zh8 hε.le hj0 qob ?_
      rw [show ls+1-1= ls by ring]
      exact qgr j0 hc.le_j0 le_rfl
end
section construction
variable (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n))
open Classical in
noncomputable def kUp (j:ℕ) (l:ℤ):ℕ :=
 if h:∃ k:ℕ,¬ Blk n ε ξ j (l+ k+1) then Nat.find h else 0
noncomputable def lUp (j:ℕ) (l:ℤ):ℤ:=l+ kUp n ε ξ j l
open Classical in
noncomputable def Zsh (j:ℕ) (l:ℤ):ℕ :=
 if h:∃ k:ℕ,k+1= j∨¬ Blk n ε ξ (j- k-1) l then Nat.find h else 0
noncomputable def Znq (p:ℕ× ℤ):ℕ× ℤ :=
 (p.1- Zsh n ε ξ p.1 (lUp n ε ξ p.1 p.2),lUp n ε ξ p.1 p.2)
noncomputable def Zqo (p:ℕ× ℤ):ℝ :=
 Real.log (ε/ nb n ξ (Znq n ε ξ p).1 (Znq n ε ξ p).2)
def tri (c:ℕ× ℤ) (s:ℝ):Set (ℕ× ℤ) :=
 {q | c.1≤ q.1∧ q.2≤ c.2 ∧
    ((q.1:ℝ)- c.1)* Real.log 9+((c.2:ℝ)- q.2)* Real.log 2≤ s}
noncomputable def Zry (p:ℕ× ℤ):Set (ℕ× ℤ):=tri (Znq n ε ξ p) (Zqo n ε ξ p)
end construction
section props
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
lemma Zcr (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:ε≤1/4)
    {j:ℕ} (hj:1≤ j) (hj2:2* j≤ n+1) (l:ℤ) :
    ∃ k:ℕ,¬ Blk n ε ξ j (l+ k+1):=by
  by_contra H
  push_neg at H
  have hH:∀ k:ℕ,nb n ξ j (l+ k+1)≤ ε:=fun k=>(H k).2.2
  have ql2:∀ k:ℕ,(2:ℝ)^ k* nb n ξ j (l+ k+1)≤ ε:=by
    intro k
    induction k with
    | zero=>simpa using hH 0
    | succ k ih =>
      have e:=Zpn (ξ:=ξ) (j:=j) (l:=l+((k+1:ℕ):ℤ)+1) (j':=j)
        (l':=l+ k+1) hj 0 1 (by simp) (by push_cast; ring) (by
          have:=hH (k+1); push_cast at this ⊢; linarith)
      have e':nb n ξ j (l+((k+1:ℕ):ℤ)+1)*2= nb n ξ j (l+ k+1):=by
        rw [e]; push_cast; ring
      calc (2:ℝ)^(k+1)* nb n ξ j (l+((k+1:ℕ):ℤ)+1) =
          2^ k*(nb n ξ j (l+((k+1:ℕ):ℤ)+1)*2):=by ring
        _=2^ k* nb n ξ j (l+ k+1):=by rw [e']
        _≤ ε:=ih
  set M:=n+1-2* j
  have hs:=Zo1 hn hξ hj hj2 (l+(2*(M+1):ℕ)+1)
  have hk:=ql2 (2*(M+1))
  have h4:(2:ℝ)^(2*(M+1))=4^ M*4:=by
    rw [pow_mul,pow_succ]; norm_num
  have h34:(3:ℝ)^ M≤4^ M:=pow_le_pow_left₀ (by norm_num) (by norm_num) M
  rw [h4] at hk
  have hnb:=Zny n ξ j (l+(2*(M+1):ℕ)+1)
  have h4M:(0:ℝ) < 4^ M:=by positivity
  have:(3:ℝ)^ M* nb n ξ j (l+(2*(M+1):ℕ)+1)≤1/16:=by
    have h1:(3:ℝ)^ M* nb n ξ j (l+(2*(M+1):ℕ)+1) ≤
        4^ M* nb n ξ j (l+(2*(M+1):ℕ)+1):=by gcongr
    nlinarith
  linarith
lemma Zq8 (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {j:ℕ} (hj:1≤ j) (hj2:2* j≤ n+1)
  (l:ℤ):0 < nb n ξ j l:=by
 have:=Zo1 hn hξ hj hj2 l
 rcases (Zny n ξ j l).lt_or_eq with h | h
 · exact h
 · rw [← h] at this; norm_num at this
open Classical in
theorem Za3 (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:ε≤1/4)
   {p:ℕ× ℤ} (hp:Blk n ε ξ p.1 p.2) :
   CornerHyp n ε ξ (Znq n ε ξ p) p.1 ∧
   (∀ i≤ kUp n ε ξ p.1 p.2,Blk n ε ξ p.1 (p.2+ i)) ∧
   (Znq n ε ξ p).1+ Zsh n ε ξ p.1 (lUp n ε ξ p.1 p.2)= p.1:=by
 obtain ⟨j0,l0⟩:=p
 obtain ⟨hj1,hjN,hnb⟩:=hp
 simp only at hj1 hjN hnb ⊢
 have qo:=Zcr hn hξ qb hε hj1 (by omega) l0 (ξ:=ξ)
 have qoe:kUp n ε ξ j0 l0= Nat.find qo:=by rw [kUp,dif_pos qo]
 have U1:∀ i≤ kUp n ε ξ j0 l0,Blk n ε ξ j0 (l0+ i):=by
   intro i hi
   rcases i with _ | i
   · simp only [Nat.cast_zero,add_zero]; exact ⟨hj1,hjN,hnb⟩
   · have:=Nat.find_min qo (show i < Nat.find qo by omega)
     push_neg at this
     simpa [add_assoc] using this
 have U2:¬ Blk n ε ξ j0 (lUp n ε ξ j0 l0+1):=by
   rw [lUp,qoe]; exact Nat.find_spec qo
 set ls:=lUp n ε ξ j0 l0
 have qbp:∃ k:ℕ,k+1= j0∨¬ Blk n ε ξ (j0- k-1) ls:=⟨j0-1,Or.inl (by omega)⟩
 have hkL:Zsh n ε ξ j0 ls= Nat.find qbp:=by rw [Zsh,dif_pos qbp]
 have hkLle:Zsh n ε ξ j0 ls≤ j0-1:=by
   rw [hkL]; exact Nat.find_min' qbp (Or.inl (by omega))
 have L1:∀ i≤ Zsh n ε ξ j0 ls,Blk n ε ξ (j0- i) ls:=by
   intro i hi
   rcases i with _ | i
   · have:=U1 (kUp n ε ξ j0 l0) le_rfl; simpa [ls,lUp] using this
   · have:=Nat.find_min qbp (show i < Nat.find qbp by omega)
     push_neg at this
     rw [show j0-(i+1)= j0- i-1 by omega]; exact this.2
 have L2:=Nat.find_spec qbp
 rw [← hkL] at L2
 have qcg:(Znq n ε ξ (j0,l0)).1= j0- Zsh n ε ξ j0 ls:=rfl
 have qe1:(Znq n ε ξ (j0,l0)).2= ls:=rfl
 refine ⟨⟨?_,?_,hjN,?_,?_,?_⟩,U1,?_⟩
 · rw [qcg]; omega
 · rw [qcg]; omega
 · intro j h h'
   rw [qcg] at h
   rw [qe1]
   have:=L1 (j0- j) (by omega)
   rwa [show j0-(j0- j)= j by omega] at this
 · rw [qe1]; exact U2
 · rw [qcg,qe1]
   rcases L2 with h | h
   · left; omega
   · right; exact h
 · rw [qcg]; omega
lemma Zqe (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε)
  (qi:(18:ℝ)^ ρ* ε≤1/100) {c:ℕ× ℤ} {j0:ℕ} (hc:CornerHyp n ε ξ c j0)
  {q:ℕ× ℤ} (hq:InT n ε ξ c q):Blk n ε ξ q.1 q.2∧2* q.1+2* ρ≤ n:=by
 obtain ⟨a,b,rfl,hK⟩:=hq
 have q4:=hc.one_le
 have hcN:c.1≤ n/2:=le_trans hc.le_j0 hc.j0_le
 have hs:=Zo1 hn hξ q4 (show 2* c.1≤ n+1 by omega) c.2
 set ns:=nb n ξ c.1 c.2
 have hns:=Zny n ξ c.1 c.2
 have h9a:(9:ℝ)^ a* ns≤ ε:=by
  refine le_trans ?_ hK; push_cast
  have:(1:ℝ)≤2^ b:=one_le_pow₀ (by norm_num)
  have:0≤(9:ℝ)^ a* ns:=by positivity
  nlinarith
 have h9ρ:(9:ℝ)^ ρ* ε≤1/100:=by
  have:(9:ℝ)^ ρ≤18^ ρ:=pow_le_pow_left₀ (by norm_num) (by norm_num) ρ
  nlinarith
 set M:=n+1-2* c.1
 have qb9:2*(a+ ρ) < M:=by
  have hM:(0:ℝ) < 3^ M:=by positivity
  have h1:(9:ℝ)^ a≤3*3^ M* ε:=by
      have:(9:ℝ)^ a*(1/3)≤9^ a*(3^ M* ns):=by gcongr
      nlinarith [pow_pos (show (0:ℝ) < 9 by norm_num) a]
  have h2:(3:ℝ)^(2*(a+ ρ)) < 3^ M:=by
      rw [pow_mul,show (3:ℝ)^2=9 by norm_num,pow_add]
      have:(9:ℝ)^ a*9^ ρ≤3*3^ M* ε*9^ ρ:=by gcongr
      nlinarith
  exact (pow_lt_pow_iff_right₀ (by norm_num:(1:ℝ) < 3)).mp h2
 refine ⟨⟨by simp only; omega,by simp only; omega,?_⟩,by simp only; omega⟩
 simp only
 exact le_trans (Zpl q4 a b rfl rfl) hK
lemma Zek {ρ:ℕ} (qb:0 < ε) (qi:(18:ℝ)^ ρ* ε≤1/100)
  {c:ℕ× ℤ} {j0:ℕ} (hc:CornerHyp n ε ξ c j0) {q q':ℕ× ℤ} (hq:Blk n ε ξ q.1 q.2)
  (hq':InT n ε ξ c q') (h1 : |(q.1:ℤ)- q'.1| ≤ ρ) (h2 : |q.2- q'.2| ≤ ρ) :
  InT n ε ξ c q:=by
 by_contra qgv
 exact Zmc hc qb qi hq.1 hq.2.1 qgv ⟨q',hq',h1,h2⟩ hq
lemma Zl7 {c:ℕ× ℤ} {j0:ℕ} (hc:CornerHyp n ε ξ c j0):InT n ε ξ c c :=
 ⟨0,0,by simp,by simpa using (hc.blk c.1 le_rfl hc.le_j0).2.2⟩
lemma Zo4 {c:ℕ× ℤ} {a b a' b':ℕ} (h:InT n ε ξ c (c.1+ a,c.2- b)) (ha:a'≤ a)
  (hb:b'≤ b):InT n ε ξ c (c.1+ a',c.2- b'):=by
 obtain ⟨a₁,b₁,he,hK⟩:=h
 simp only [Prod.mk.injEq] at he
 obtain ⟨h1,h2⟩:=he
 have ha1:a₁= a:=by omega
 have hb1:b₁= b:=by omega
 subst ha1 hb1
 refine ⟨a',b',rfl,le_trans ?_ hK⟩
 have:=Zny n ξ c.1 c.2
 push_cast
 gcongr <;> norm_num
theorem Zck (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε)
    (hρ:1≤ ρ) (qi:(18:ℝ)^ ρ* ε≤1/100) {p:ℕ× ℤ} (hp:Blk n ε ξ p.1 p.2) :
    InT n ε ξ (Znq n ε ξ p) p:=by
  have hε:ε≤1/4:=by
    have:(1:ℝ)≤18^ ρ:=one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨hc,U1,qg⟩:=Za3 hn hξ qb hε hp
  set c:=Znq n ε ξ p
  set kL:=Zsh n ε ξ p.1 (lUp n ε ξ p.1 p.2)
  have hc2:c.2= p.2+ kUp n ε ξ p.1 p.2:=rfl
  have qha:∀ i≤ kL,InT n ε ξ c (c.1+ i,c.2):=by
    intro i
    induction i with
    | zero=>intro _; simpa using Zl7 hc
    | succ i ih =>
      intro hi
      refine Zek qb qi hc (q':=(c.1+ i,c.2)) ?_ (ih (by omega)) ?_ ?_
      · exact hc.blk _ (by simp only; omega) (by simp only; omega)
      · simp only; push_cast; rw [abs_le]; constructor <;> push_cast <;> omega
      · simp
  have qgo:∀ i≤ kUp n ε ξ p.1 p.2,InT n ε ξ c (p.1,c.2- i):=by
    intro i
    induction i with
    | zero=>intro _; have:=qha kL le_rfl; rw [qg] at this; simpa using this
    | succ i ih =>
      intro hi
      refine Zek qb qi hc (q':=(p.1,c.2- i)) ?_ (ih (by omega)) ?_ ?_
      · have:=U1 (kUp n ε ξ p.1 p.2-(i+1)) (by omega)
        simp only
        rwa [show p.2+((kUp n ε ξ p.1 p.2-(i+1):ℕ):ℤ)= c.2-((i+1:ℕ):ℤ) by
         rw [hc2]; omega] at this
      · simp
      · simp only; push_cast; rw [abs_le]; constructor <;> linarith
  have:=qgo (kUp n ε ξ p.1 p.2) le_rfl
  rwa [hc2,show p.2+(kUp n ε ξ p.1 p.2:ℤ)- kUp n ε ξ p.1 p.2= p.2 by ring] at this
open Classical in
theorem Zbl (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε)
  (hρ:1≤ ρ) (qi:(18:ℝ)^ ρ* ε≤1/100) {p:ℕ× ℤ} (hp:Blk n ε ξ p.1 p.2)
  {q:ℕ× ℤ} (hq:InT n ε ξ (Znq n ε ξ p) q) :
  Znq n ε ξ q= Znq n ε ξ p:=by
 have hε:ε≤1/4:=by
  have:(1:ℝ)≤18^ ρ:=one_le_pow₀ (by norm_num)
  nlinarith
 obtain ⟨hc, -, -⟩:=Za3 hn hξ qb hε hp
 set c:=Znq n ε ξ p with qc9
 have hqB:=(Zqe hn hξ qb qi hc hq).1
 obtain ⟨a,b,rfl,hK⟩:=hq
 have qg4:InT n ε ξ c (c.1+ a,c.2- b):=⟨a,b,rfl,hK⟩
 have hin:InT n ε ξ c (c.1+ a,c.2):=by
  simpa using Zo4 qg4 le_rfl (Nat.zero_le b)
 have qed:¬ Blk n ε ξ (c.1+ a) (c.2+1):=by
  refine Zmc hc qb qi (q:=(c.1+ a,c.2+1)) hqB.1 hqB.2.1 ?_
    ⟨(c.1+ a,c.2),hin,by simp,by simp; exact_mod_cast hρ⟩
  rintro ⟨a₁,b₁,he, -⟩
  simp only [Prod.mk.injEq] at he; omega
 have qop:∃ k:ℕ,¬ Blk n ε ξ (c.1+ a) (c.2- b+ k+1) :=
  ⟨b,by rw [show c.2-(b:ℤ)+ b+1= c.2+1 by ring]; exact qed⟩
 have hkU:kUp n ε ξ (c.1+ a) (c.2- b)= b:=by
  rw [kUp,dif_pos qop,Nat.find_eq_iff]
  refine ⟨?_,fun k hk=>?_⟩
  · rw [show c.2-(b:ℤ)+ b+1= c.2+1 by ring]; exact qed
  · push_neg
    have:=(Zqe hn hξ qb qi hc (Zo4 qg4 le_rfl (show b- k-1≤ b by omega))).1
    rwa [show c.2-((b- k-1:ℕ):ℤ)= c.2- b+ k+1 by omega] at this
 have hlU:lUp n ε ξ (c.1+ a) (c.2- b)= c.2:=by rw [lUp,hkU]; ring
 have qbp:∃ k:ℕ,k+1= c.1+ a∨¬ Blk n ε ξ (c.1+ a- k-1) c.2 :=
  ⟨c.1+ a-1,Or.inl (by have:=hc.one_le; omega)⟩
 have hkL:Zsh n ε ξ (c.1+ a) c.2= a:=by
  rw [Zsh,dif_pos qbp,Nat.find_eq_iff]
  refine ⟨?_,fun k hk=>?_⟩
  · rcases hc.left with h | h
    · left; omega
    · right; rwa [show c.1+ a- a-1= c.1-1 by omega]
  · push_neg
    refine ⟨by have:=hc.one_le; omega,?_⟩
    have:=(Zqe hn hξ qb qi hc (Zo4 qg4 (show a- k-1≤ a by omega)
        (Nat.zero_le b))).1
    simp only [Nat.cast_zero,sub_zero] at this
    rwa [show c.1+(a- k-1)= c.1+ a- k-1 by omega] at this
 simp only [Znq] at hlU hkL ⊢
 rw [hlU,hkL]
 simp only [Nat.add_sub_cancel]
lemma Zi6 {c:ℕ× ℤ} (qb:0 < ε) (hns:0 < nb n ξ c.1 c.2) (q:ℕ× ℤ) :
   q∈ tri c (Real.log (ε/ nb n ξ c.1 c.2))↔ InT n ε ξ c q:=by
 set ns:=nb n ξ c.1 c.2
 have key:∀ a b:ℕ,((a:ℝ)* Real.log 9+(b:ℝ)* Real.log 2≤ Real.log (ε/ ns) ↔
      ((9^ a*2^ b:ℕ):ℝ)* ns≤ ε):=by
   intro a b
   rw [← Real.log_pow,← Real.log_pow,← Real.log_mul (by positivity) (by positivity),
      Real.log_le_log_iff (by positivity) (by positivity),le_div_iff₀ hns]
   push_cast; rfl
 constructor
 · rintro ⟨h1,h2,h3⟩
   obtain ⟨a,ha⟩:∃ a:ℕ,q.1= c.1+ a:=⟨q.1- c.1,by omega⟩
   obtain ⟨b,hb⟩:=Int.eq_ofNat_of_zero_le (show 0≤ c.2- q.2 by omega)
   refine ⟨a,b,Prod.ext ha (by simp only; omega),(key a b).mp ?_⟩
   have e1:(q.1:ℝ)- c.1= a:=by rw [ha]; push_cast; ring
   have e2:(c.2:ℝ)- q.2= b:=by exact_mod_cast hb
   rwa [e1,e2] at h3
 · rintro ⟨a,b,rfl,hK⟩
   refine ⟨by simp,by simp,?_⟩
   simp only
   have e1:((c.1+ a:ℕ):ℝ)- c.1= a:=by push_cast; ring
   have e2:(c.2:ℝ)-((c.2- b:ℤ):ℝ)= b:=by push_cast; ring
   rw [e1,e2]; exact (key a b).mpr hK
theorem Zp5 (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε) (hρ:1≤ ρ)
   (qi:(18:ℝ)^ ρ* ε≤1/100) (p:ℕ× ℤ) (hp:Blk n ε ξ p.1 p.2) :
   p∈ Zry n ε ξ p∧0≤ Zqo n ε ξ p ∧
   (∀ q∈ Zry n ε ξ p,Blk n ε ξ q.1 q.2∧2* q.1+2* ρ≤ n ∧
    Zry n ε ξ q= Zry n ε ξ p) ∧
   (∀ q:ℕ× ℤ,q∉ Zry n ε ξ p→1≤ q.1→ q.1≤ n/2 →
    (∃ q'∈ Zry n ε ξ p,|(q.1:ℤ)- q'.1| ≤ ρ ∧ |q.2- q'.2| ≤ ρ) →
    Zql n ε ξ q.1 q.2):=by
 have hε:ε≤1/4:=by
   have:(1:ℝ)≤18^ ρ:=one_le_pow₀ (by norm_num)
   nlinarith
 obtain ⟨hc, -, -⟩:=Za3 hn hξ qb hε hp
 set c:=Znq n ε ξ p with qc9
 have hns:0 < nb n ξ c.1 c.2 :=
   Zq8 hn hξ hc.one_le (by have:=hc.le_j0; have:=hc.j0_le; omega) c.2
 have qak:∀ q,q∈ Zry n ε ξ p↔ InT n ε ξ c q:=fun q=>Zi6 qb hns q
 refine ⟨(qak p).mpr (Zck hn hξ qb hρ qi hp),?_,?_,?_⟩
 · unfold Zqo
   apply Real.log_nonneg
   rw [le_div_iff₀ hns,one_mul]
   exact (hc.blk c.1 le_rfl hc.le_j0).2.2
 · intro q hq
   rw [qak] at hq
   obtain ⟨hqB,hqS⟩:=Zqe hn hξ qb qi hc hq
   refine ⟨hqB,hqS,?_⟩
   have:=Zbl hn hξ qb hρ qi hp hq
   unfold Zry Zqo
   rw [this]
 · intro q hq hq1 hqN ⟨q',hq',h1,h2⟩
   rw [qak] at hq hq'
   rw [Zjo]
   exact ⟨hq1,hqN,Zmc hc qb qi hq1 hqN hq ⟨q',hq',h1,h2⟩⟩
theorem Zdh (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε) (hρ:1≤ ρ)
  (qi:(18:ℝ)^ ρ* ε≤1/100) {p p':ℕ× ℤ} (hp:Blk n ε ξ p.1 p.2)
  (hp':Blk n ε ξ p'.1 p'.2) {x:ℕ× ℤ} (hx:x∈ Zry n ε ξ p) (hx':x∈ Zry n ε ξ p') :
  Zry n ε ξ p= Zry n ε ξ p':=by
 rw [← ((Zp5 hn hξ qb hρ qi p hp).2.2.1 x hx).2.2,
  ((Zp5 hn hξ qb hρ qi p' hp').2.2.1 x hx').2.2]
end props
end TaoCollatz
end Tao_Sec7Triangle

section Tao_LocalBound
open Finset
namespace TaoCollatz
end TaoCollatz
end Tao_LocalBound

section Tao_Sec7Mono
open Finset Filter Topology
namespace TaoCollatz
noncomputable def g4 (i:ℕ):ℝ:=1/4*(3/4)^ i
lemma Zm3 (i:ℕ):0≤ g4 i:=by unfold g4; positivity
lemma Zoc:HasSum g4 1:=by
 have h:=(hasSum_geometric_of_lt_one (by norm_num:(0:ℝ)≤3/4)
  (by norm_num:(3/4:ℝ) < 1)).mul_left (1/4)
 rw [show (1:ℝ)=1/4*(1-3/4)⁻¹ by norm_num]; exact h
lemma Zev {f:ℕ→ ℝ} {B:ℝ} (qy:∀ i,0≤ f i) (hfB:∀ i,f i≤ B) :
  Summable fun i=>g4 i* f i :=
 Summable.of_nonneg_of_le (fun i=>mul_nonneg (Zm3 i) (qy i))
  (fun i=>mul_le_mul_of_nonneg_left (hfB i) (Zm3 i)) (Zoc.summable.mul_right B)
lemma Zou {n:ℕ} (ε:ℝ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:n/2 < j) (l:ℤ) :
  Qf n ε ξ j l=1:=by
 have hw:¬ Zql n ε ξ j l:=fun h=>by have:=h.2.1; omega
 simp [Qf,hw,Zm7 ε ξ hj.le l]
lemma Zim {f:ℕ→ ℝ} {B:ℝ} (qy:∀ i,0≤ f i) (hfB:∀ i,f i≤ B) (j:ℕ) :
   ∑' i,g4 i* f (j+ i+1) =
      1/4* f (j+1)+3/4*∑' i,g4 i* f (j+1+ i+1):=by
 have hs:=Zev (fun i=>qy (j+ i+1)) (fun i=>hfB (j+ i+1))
 rw [hs.tsum_eq_zero_add,← tsum_mul_left]
 congr 1
 · simp [g4]
 · congr 1; funext i; unfold g4
   rw [show j+(i+1)+1= j+1+ i+1 by ring]; ring
theorem Zi5 {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {f:ℕ→ ℝ} {B:ℝ}
    (qy:∀ i,0≤ f i) (hfB:∀ i,f i≤ B) (j:ℕ)
    (hQ:∀ j',j < j'→∀ l',Qf n ε ξ j' l'≤ f j') :
    ∀ l,Phi n ε ξ j l≤∑' i,g4 i* f (j+ i+1):=by
  set F:ℕ→ ℝ:=fun j'=>∑' i,g4 i* f (j'+ i+1) with hF
  suffices H:∀ d j',j≤ j'→ n/2- j'= d→∀ l,Phi n ε ξ j' l≤ F j' from
    fun l=>H _ j le_rfl rfl l
  intro d
  induction d with
  | zero =>
    intro j' qp hd l
    rw [Zm7 ε ξ (by omega) l]
    have hs:=Zev (fun i=>qy (j'+ i+1)) (fun i=>hfB (j'+ i+1))
    calc (1 : ℝ) = ∑' i, g4 i * 1 := by simp [Zoc.tsum_eq]
      _ ≤ F j' := by
        apply (Zoc.summable.mul_right 1).tsum_le_tsum _ hs
        intro i
        apply mul_le_mul_of_nonneg_left _ (Zm3 i)
        have:=hQ (j'+ i+1) (by omega) l
        rwa [Zou ε ξ (by omega)] at this
  | succ d ih =>
    intro j' qp hd l
    have hjN:j' < n/2:=by omega
    have hF1:∀ l',Phi n ε ξ (j'+1) l'≤ F (j'+1):=fun l'=>ih _ (by omega) (by omega) l'
    have hFn:0≤ F (j'+1) :=
      tsum_nonneg fun i=>mul_nonneg (Zm3 i) (qy _)
    rw [Zpj ε ξ hjN l]
    open Classical in
    have qj : ∀ c : ℕ, Zp4 c *
        (if c=1∧ Zql n ε ξ (j'+1) (l+3) then Real.exp (-ε^3) else 1) *
        Phi n ε ξ (j'+1) (l+((c+2:ℕ):ℤ)) ≤
        Zp4 c* F (j'+1)-(if c=1 then 1/4*(F (j'+1)- f (j'+1)) else 0):=by
      intro c
      by_cases hc:c=1
      · subst hc
        have hq:=hQ (j'+1) (by omega) (l+3)
        have e : (if 1 = 1 ∧ Zql n ε ξ (j' + 1) (l + 3) then Real.exp (-ε ^ 3) else 1) *
            Phi n ε ξ (j'+1) (l+((1+2:ℕ):ℤ))= Qf n ε ξ (j'+1) (l+3):=by
          unfold Qf; push_cast; simp
        rw [mul_assoc,e]
        simp only [if_true]
        have hp:Zp4 1=1/4:=by unfold Zp4; norm_num
        rw [hp]; linarith
      · simp only [hc,false_and,if_false,mul_one,sub_zero]
        exact mul_le_mul_of_nonneg_left (hF1 _) (Zfi c)
    have hs1:Summable fun c:ℕ=>Zp4 c* F (j'+1):=Zdj.mul_right _
    have hs2 : Summable fun c : ℕ =>
        (if c=1 then 1/4*(F (j'+1)- f (j'+1)) else 0:ℝ) :=
      summable_of_ne_finset_zero (s:={1}) (fun c hc=>by simp at hc; simp [hc])
    have hsT:Summable fun c:ℕ=>Zp4 c *
        (if c=1∧ Zql n ε ξ (j'+1) (l+3) then Real.exp (-ε^3) else 1) *
        Phi n ε ξ (j'+1) (l+((c+2:ℕ):ℤ)):=by
      refine Summable.of_nonneg_of_le (fun c=>?_) (fun c=>?_) Zdj
      · have:=(Zce n hε ξ (j'+1) (l+((c+2:ℕ):ℤ))).1
        have:=Zfi c
        split_ifs <;> positivity
      · have h1:=(Zce n hε ξ (j'+1) (l+((c+2:ℕ):ℤ)))
        have:=Zfi c
        have he:Real.exp (-ε^3)≤1:=by
          rw [Real.exp_le_one_iff]; have:=pow_nonneg hε 3; linarith
        split_ifs
        · nlinarith [Real.exp_pos (-ε^3),mul_le_mul he h1.2 h1.1 zero_le_one]
        · nlinarith
    have qg : ∑' c : ℕ, (Zp4 c * F (j' + 1) -
        (if c=1 then 1/4*(F (j'+1)- f (j'+1)) else 0)) =
        1/4* f (j'+1)+3/4* F (j'+1):=by
      rw [hs1.tsum_sub hs2,tsum_mul_right,Zfr.tsum_eq,tsum_ite_eq]; ring
    calc _≤ _:=hsT.tsum_le_tsum qj (hs1.sub hs2)
      _=1/4* f (j'+1)+3/4* F (j'+1):=qg
      _= F j':=(Zim qy hfB j').symm
lemma Zoq {A M:ℝ} (hA:0 < A) (hM:1≤ M) {a:ℕ} (ha:1≤ a) :
   (M/ max (M- a) 1)^ A≤ Real.exp (2* a* A/ M)+(2* a)^(⌈A⌉₊+1)/ M:=by
 have qq:0 < M:=by linarith
 have ha1:(1:ℝ)≤ a:=by exact_mod_cast ha
 have hmx:1≤ max (M- a) 1:=le_max_right _ _
 have hq0:0≤ M/ max (M- a) 1:=by positivity
 have e0:0≤ Real.exp (2* a* A/ M):=(Real.exp_pos _).le
 have p0:0≤(2*(a:ℝ))^(⌈A⌉₊+1)/ M:=by positivity
 by_cases h2:2*(a:ℝ)≤ M
 · have hma:max (M- a) 1= M- a:=max_eq_left (by linarith)
   rw [hma]
   have qd:0 < M- a:=by linarith
   have h1:M/(M- a)≤1+2* a/ M:=by
      rw [div_le_iff₀ qd]
      have:M≤(1+2* a/ M)*(M- a)↔0≤ a*(M-2* a)/ M:=by
       constructor <;> intro h <;> [skip; skip] <;>
       · field_simp at h ⊢; nlinarith
      rw [this]; apply div_nonneg _ qq.le; nlinarith
   have h3:(M/(M- a))^ A≤(1+2* a/ M)^ A :=
      Real.rpow_le_rpow (by positivity) h1 hA.le
   have h4:(1+2* a/ M)^ A≤ Real.exp (2* a/ M)^ A:=by
      apply Real.rpow_le_rpow (by positivity) _ hA.le
      linarith [Real.add_one_le_exp (2* a/ M)]
   rw [← Real.exp_mul] at h4
   have:2*(a:ℝ)/ M* A=2* a* A/ M:=by ring
   rw [this] at h4
   linarith
 · push Not at h2
   have hq:M/ max (M- a) 1≤2* a:=by
      rw [div_le_iff₀ (by linarith)]; nlinarith
   have hb1:(1:ℝ)≤2* a:=by linarith
   have h3:(M/ max (M- a) 1)^ A≤(2*(a:ℝ))^ A:=Real.rpow_le_rpow hq0 hq hA.le
   have h4:(2*(a:ℝ))^ A≤(2*(a:ℝ))^(⌈A⌉₊:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb1 (Nat.le_ceil A)
   rw [Real.rpow_natCast] at h4
   have h5:(2*(a:ℝ))^⌈A⌉₊≤(2*(a:ℝ))^(⌈A⌉₊+1)/ M:=by
      rw [le_div_iff₀ qq,pow_succ]
      exact mul_le_mul_of_nonneg_left h2.le (by positivity)
   linarith
lemma Zd0 (k:ℕ):Summable fun i:ℕ=>g4 i*(2*((i+1:ℕ):ℝ))^ k:=by
 have h:=summable_pow_mul_geometric_of_norm_lt_one k (r:=(3/4:ℝ)) (by norm_num)
 have h':=(summable_nat_add_iff 1).mpr h
 have:=h'.mul_left (2^ k*(1/4)*(4/3))
 refine this.congr (fun i=>?_)
 unfold g4; push_cast; rw [mul_pow,pow_succ]; ring
theorem Zlz {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
  ∃ C₀ : ℕ, ∀ m : ℕ, C₀ ≤ m → Summable (fun i : ℕ =>
    g4 i*(((m:ℝ)+1)/ max ((m:ℝ)+1-((i+1:ℕ):ℝ)) 1)^ A) ∧
    Real.exp (-ε^3)*∑' i:ℕ,
        g4 i*(((m:ℝ)+1)/ max ((m:ℝ)+1-((i+1:ℕ):ℝ)) 1)^ A≤1:=by
 set k:=⌈A⌉₊+1
 set S:=∑' i:ℕ,g4 i*(2*((i+1:ℕ):ℝ))^ k
 have ht:Tendsto (fun m:ℕ=>Real.exp (2* A*(1/((m:ℝ)+1)))) atTop (𝓝 1):=by
  have:=(tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2* A))
  rw [mul_zero] at this
  have h2:=(Real.continuous_exp.tendsto 0).comp this
  rw [Real.exp_zero] at h2
  exact h2
 have qdq:Tendsto (fun m:ℕ =>
    Real.exp (2* A*(1/((m:ℝ)+1)))/4 /
        (1-3/4* Real.exp (2* A*(1/((m:ℝ)+1)))) +
        S*(1/((m:ℝ)+1))) atTop (𝓝 1):=by
  have h1:=((ht.div_const 4).div ((tendsto_const_nhds (x:=(1:ℝ))).sub (ht.const_mul (3/4)))
    (by norm_num)).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul S)
  have qpx:(1/4/(1-3/4*1)+ S*0:ℝ)=1:=by norm_num
  rw [qpx] at h1; exact h1
 have qo6:=(tendsto_order.1 qdq).2 (Real.exp (ε^3))
  (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity))
 have qp1:=(tendsto_order.1 ht).2 (4/3) (by norm_num)
 obtain ⟨C₀,hC₀⟩:=eventually_atTop.1 (qo6.and qp1)
 refine ⟨C₀,fun m hm=>?_⟩
 obtain ⟨q9,ht43⟩:=hC₀ m hm
 set M:ℝ:=(m:ℝ)+1 with qa0
 have hM : 1 ≤ M := by have:(0:ℝ)≤ m:=by positivity
                       linarith
 set t:=Real.exp (2* A*(1/ M)) with ql5
 have ht0:0 < t:=Real.exp_pos _
 have qbc : HasSum (fun i : ℕ => g4 i * t ^ (i + 1)) (t / 4 / (1 - 3 / 4 * t)) := by
  have:=(hasSum_geometric_of_lt_one (by positivity:(0:ℝ)≤3/4* t)
    (by linarith)).mul_left (t/4)
  have e:(fun i:ℕ=>g4 i* t^(i+1))= fun i=>t/4*(3/4* t)^ i:=by
    funext i; unfold g4; rw [mul_pow,pow_succ]; ring
  rw [e,show t/4/(1-3/4* t)= t/4*(1-3/4* t)⁻¹ by ring]; exact this
 have hpt : ∀ i : ℕ, g4 i * (M / max (M - ((i + 1 : ℕ) : ℝ)) 1) ^ A ≤
    g4 i* t^(i+1)+1/ M*(g4 i*(2*((i+1:ℕ):ℝ))^ k):=by
  intro i
  have:=Zoq hA hM (a:=i+1) (by omega)
  have e:Real.exp (2*((i+1:ℕ):ℝ)* A/ M)= t^(i+1):=by
    rw [ql5,← Real.exp_nat_mul]; congr 1; field_simp
  rw [e] at this
  have:=mul_le_mul_of_nonneg_left this (Zm3 i)
  calc _≤ _:=this
    _= _:=by ring
 have hsR : Summable fun i : ℕ =>
    g4 i* t^(i+1)+1/ M*(g4 i*(2*((i+1:ℕ):ℝ))^ k) :=
  qbc.summable.add ((Zd0 k).mul_left _)
 have hsL : Summable fun i : ℕ => g4 i * (M / max (M - ((i + 1 : ℕ) : ℝ)) 1) ^ A :=
  Summable.of_nonneg_of_le (fun i=>mul_nonneg (Zm3 i)
    (Real.rpow_nonneg (by positivity) _)) hpt hsR
 refine ⟨hsL,?_⟩
 have qh:=hsL.tsum_le_tsum hpt hsR
 rw [qbc.summable.tsum_add ((Zd0 k).mul_left _),qbc.tsum_eq,tsum_mul_left] at qh
 have qkq:∑' i:ℕ,g4 i*(M/ max (M-((i+1:ℕ):ℝ)) 1)^ A < Real.exp (ε^3):=by
  refine lt_of_le_of_lt qh ?_
  convert q9 using 2; rw [mul_comm]
 have he:Real.exp (-ε^3)* Real.exp (ε^3)=1:=by rw [← Real.exp_add]; simp
 have:=Real.exp_pos (-ε^3)
 nlinarith
def Zop (ε:ℝ) (A:ℝ) (P:∀ n:ℕ,ZMod (3^ n)→ ℕ→ ℕ→ ℤ→ Prop):Prop :=
  ∃ C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m:ℕ,C₀≤ m→ m+1≤ n/2→∀ K:ℝ,Zsp n ε ξ A m K →
    ∀ l:ℤ,1≤ n/2-(m+1)→ P n ξ m (n/2-(m+1)) l →
      mw n (n/2-(m+1))^ A* Qf n ε ξ (n/2-(m+1)) l≤ K
def Zsd (ε:ℝ):Prop :=
 ∀ A:ℝ,0 < A→ Zop ε A (fun n ξ _ j l=>Zql n ε ξ j l)
lemma Zc8 {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} {A:ℝ} {m:ℕ} {K:ℝ}
  (h:Zsp n ε ξ A m K):1≤ K:=by
 have hm0:(0:ℝ)≤ m:=by positivity
 have qh:((n/2:ℕ):ℝ)- m≤((n/2+1:ℕ):ℝ):=by push_cast; linarith
 have:=h (n/2+1) (by omega) 0 qh
 rw [Zou ε ξ (by omega)] at this
 have hmw:mw n (n/2+1)=1:=by unfold mw; apply max_eq_right; push_cast; linarith
 rwa [hmw,Real.one_rpow,mul_one] at this
lemma Zrn {n m:ℕ} (hm:m+1≤ n/2) (a:ℕ) :
  mw n (n/2-(m+1)+ a)= max ((m:ℝ)+1- a) 1:=by
 unfold mw; congr 1
 have:((n/2-(m+1):ℕ):ℝ)=((n/2:ℕ):ℝ)-(m+1):=by
  rw [Nat.cast_sub hm]; push_cast; ring
 push_cast [this]; ring
lemma Zgn {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} {A:ℝ} {m:ℕ} {K:ℝ}
  (h:Zsp n ε ξ A m K) (hm:m+1≤ n/2) (j':ℕ) (qp:n/2-(m+1) < j') (l':ℤ) :
  Qf n ε ξ j' l'≤ K* mw n j'^(-A):=by
 have h1:=h j' (by omega) l' (by
  have:n/2- m≤ j':=by omega
  have:((n/2- m:ℕ):ℝ)≤ j':=by exact_mod_cast this
  rw [Nat.cast_sub (by omega)] at this; exact this)
 have hp:0 < mw n j'^ A:=Real.rpow_pos_of_pos (Zqw n j') A
 rw [Real.rpow_neg (Zqw n j').le,← div_eq_mul_inv,le_div_iff₀ hp]
 linarith
theorem Zr7 {ε:ℝ} (hε:0 < ε):Zsd ε:=by
  intro A hA
  obtain ⟨C₀,hC₀⟩:=Zlz hA hε
  refine ⟨C₀,fun n hn ξ hξ m hm qr K hK l hj hW=>?_⟩
  set j:=n/2-(m+1) with qe3
  have hK1:=Zc8 hK
  set f:ℕ→ ℝ:=fun j'=>K* mw n j'^(-A) with hf
  have qy:∀ i,0≤ f i:=fun i=>mul_nonneg (by linarith) (Real.rpow_pos_of_pos (Zqw n i) _).le
  have hfB:∀ i,f i≤ K:=fun i=>by
     have:mw n i^(-A)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (Zmu n i) (by linarith)
     simp only [hf]; nlinarith
  have qeb:=Zi5 hε.le ξ qy hfB j (fun j' qp l'=>Zgn hK qr j' qp l') l
  obtain ⟨qg,hgain⟩:=hC₀ m hm
  have hQ:Qf n ε ξ j l= Real.exp (-ε^3)* Phi n ε ξ j l:=by simp [Qf,hW]
  have qdm:mw n j=(m:ℝ)+1:=by
     have:=Zrn qr 0; simp only [add_zero,Nat.cast_zero,sub_zero] at this
     rw [this]; apply max_eq_left; have:(0:ℝ)≤ m:=by positivity
     linarith
  have qj:∀ i,(m+1:ℝ)^ A*(g4 i* f (j+ i+1)) =
      K*(g4 i*(((m:ℝ)+1)/ max ((m:ℝ)+1-((i+1:ℕ):ℝ)) 1)^ A):=by
     intro i
     simp only [hf]
     rw [show j+ i+1= n/2-(m+1)+(i+1) by omega,Zrn qr,
      Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity)]
     ring
  have hs2:=Zev (fun i=>qy (j+ i+1)) (fun i=>hfB (j+ i+1))
  have hmA:0 < ((m:ℝ)+1)^ A:=Real.rpow_pos_of_pos (by positivity) A
  rw [qdm,hQ]
  calc ((m:ℝ)+1)^ A*(Real.exp (-ε^3)* Phi n ε ξ j l)
      ≤ ((m:ℝ)+1)^ A*(Real.exp (-ε^3)*∑' i,g4 i* f (j+ i+1)):=by
        gcongr
     _= Real.exp (-ε^3)*∑' i,((m+1:ℝ)^ A*(g4 i* f (j+ i+1))):=by
        rw [tsum_mul_left]; ring
     _= K*(Real.exp (-ε^3)*∑' i:ℕ,
         g4 i*(((m:ℝ)+1)/ max ((m:ℝ)+1-((i+1:ℕ):ℝ)) 1)^ A):=by
        simp_rw [qj]; rw [tsum_mul_left]; ring
     _≤ K*1:=by gcongr
     _= K:=mul_one K
noncomputable def Zsa (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℤ :=
 (Znq n ε ξ (j,l)).2- l
def Zsg (ε:ℝ):Prop :=
  ∀ A:ℝ,0 < A→ Zop ε A (fun n ξ m j l=>Blk n ε ξ j l ∧
    (Zsa n ε ξ j l:ℝ)≤((m:ℝ)+1)/ Real.log ((m:ℝ)+1)^2)
def Zsj (ε:ℝ):Prop :=
  ∀ A:ℝ,0 < A→ Zop ε A (fun n ξ m j l=>Blk n ε ξ j l ∧
    ((m:ℝ)+1)/ Real.log ((m:ℝ)+1)^2 < (Zsa n ε ξ j l:ℝ))
theorem Zak {ε:ℝ} (hε:0 < ε) (h2:Zsg ε) (h3:Zsj ε) :
  Zh7 ε:=by
 intro A hA
 obtain ⟨C₁,h1⟩:=Zr7 hε A hA
 obtain ⟨C₂,h2⟩:=h2 A hA
 obtain ⟨C₃,h3⟩:=h3 A hA
 refine ⟨max C₁ (max C₂ C₃),fun n hn ξ hξ m hm qr K hK j hj l hjl=>?_⟩
 by_cases qg0:((n/2:ℕ):ℝ)- m≤ j
 · exact hK j hj l qg0
 ·
  have hje:j= n/2-(m+1):=by
    push Not at qg0
    push_cast at hjl
    have h1:(j:ℝ) < ((n/2- m:ℕ):ℝ):=by rw [Nat.cast_sub (by omega)]; exact qg0
    have h2:((n/2-(m+1):ℕ):ℝ)≤ j:=by
        rw [Nat.cast_sub qr]; push_cast; linarith
    have:=Nat.cast_lt.mp h1; have:=Nat.cast_le.mp h2; omega
  subst hje
  have hjN:n/2-(m+1)≤ n/2:=Nat.sub_le _ _
  by_cases hW:Zql n ε ξ (n/2-(m+1)) l
  · exact h1 n hn ξ hξ m (le_of_max_le_left hm) qr K hK l hj hW
  · have hB:Blk n ε ξ (n/2-(m+1)) l:=by
        by_contra hB; exact hW (Zjo.mpr ⟨hj,hjN,hB⟩)
    rcases le_or_gt (Zsa n ε ξ (n/2-(m+1)) l:ℝ)
         (((m:ℝ)+1)/ Real.log ((m:ℝ)+1)^2) with hs | hs
    · exact h2 n hn ξ hξ m (le_trans (le_max_left _ _) (le_of_max_le_right hm)) qr K hK l hj
         ⟨hB,hs⟩
    · exact h3 n hn ξ hξ m (le_trans (le_max_right _ _) (le_of_max_le_right hm)) qr K hK l hj
         ⟨hB,hs⟩
theorem Zo {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100)
  (h5:Zdx) (h2:Zsg ε) (h3:Zsj ε):TaoTheorem :=
 Za qb hε1 h5 (Zak qb h2 h3)
end TaoCollatz
end Tao_Sec7Mono

section Tao_Sec7Hold
open Finset Filter Topology
namespace TaoCollatz
lemma Zko {α β:Type*} {F:α→ β→ ℝ} (h0:∀ a b,0≤ F a b) {u:α→ ℝ}
  (hu:∀ a,HasSum (F a) (u a)) {U:ℝ} (hU:HasSum u U) :
  HasSum (fun b=>∑' a,F a b) U:=by
 have hs:Summable (fun p:α× β=>F p.1 p.2) :=
  (summable_prod_of_nonneg (fun p=>h0 p.1 p.2)).2 ⟨fun a=>(hu a).summable,by
      simp only [(hu _).tsum_eq]; exact hU.summable⟩
 have hA:HasSum (fun p:α× β=>F p.1 p.2) U:=by
  have:=hs.hasSum.prod_fiberwise (fun a=>hu a)
  rw [hU.unique this]; exact hs.hasSum
 have hB:HasSum (fun p:β× α=>F p.2 p.1) U:=(Equiv.prodComm β α).hasSum_iff.mpr hA
 exact hB.prod_fiberwise (fun b=>(hB.summable.prod_factor b).hasSum)
lemma Zhw {α:Type*} {f f':α→ ℝ} {a a':ℝ} (h:HasSum f a) (hf:∀ x,f x= f' x)
  (ha:a= a'):HasSum f' a':=by
 have:f= f':=funext hf
 subst this; subst ha; exact h
lemma Zi7:Zp4 1=1/4:=by unfold Zp4; norm_num
noncomputable def pW' (c:ℕ):ℝ:=4/3*(Zp4 c- if c=1 then 1/4 else 0)
lemma Zl8 (c:ℕ):0≤ pW' c:=by
 unfold pW'
 split_ifs with h
 · subst h; rw [Zi7]; norm_num
 · have:=Zfi c; linarith
lemma Zk3:HasSum pW' 1:=by
 have:=(Zfr.sub (hasSum_ite_eq 1 (1/4:ℝ))).mul_left (4/3)
 have e:(4/3*(1-1/4):ℝ)=1:=by norm_num
 rw [e] at this; exact this
lemma Zb7 (c:ℕ):3/4* pW' c= if c=1 then 0 else Zp4 c:=by
 unfold pW'; split_ifs with h
 · subst h; rw [Zi7]; norm_num
 · ring
noncomputable def cW:ℕ→ ℤ→ ℝ
 | 0,b=>if b=0 then 1 else 0
 | a+1,b=>∑' c:ℕ,pW' c* cW a (b-((c+2:ℕ):ℤ))
lemma Zqa (a:ℕ) (b:ℤ):cW (a+1) b=∑' c:ℕ,pW' c* cW a (b-((c+2:ℕ):ℤ)) :=
 rfl
lemma Zdg:∀ a,(∀ b,0≤ cW a b)∧ HasSum (cW a) 1
   | 0=>⟨fun b=>by simp only [cW]; split_ifs <;> norm_num,by
      have:=hasSum_ite_eq (0:ℤ) (1:ℝ); exact this⟩
   | a+1=>by
     obtain ⟨h0,h1⟩:=Zdg a
     have hsh:∀ c:ℕ,HasSum (fun b:ℤ=>pW' c* cW a (b-((c+2:ℕ):ℤ))) (pW' c*1) :=
      fun c=>((Equiv.subRight ((c+2:ℕ):ℤ)).hasSum_iff.mpr h1).mul_left _
     refine ⟨fun b=>tsum_nonneg fun c=>mul_nonneg (Zl8 c) (h0 _),?_⟩
     have hU:HasSum (fun c=>pW' c*1) 1:=by simpa using Zk3
     have:=Zko (F:=fun c b=>pW' c* cW a (b-((c+2:ℕ):ℤ)))
      (fun c b=>mul_nonneg (Zl8 c) (h0 _)) hsh hU
     exact this
lemma Zoi (a:ℕ) (b:ℤ):0≤ cW a b:=(Zdg a).1 b
lemma Znt (a:ℕ):HasSum (cW a) 1:=(Zdg a).2
section Zr8
variable {g:ℕ→ ℤ→ ℝ} {B:ℝ}
noncomputable def Zr4 (g:ℕ→ ℤ→ ℝ) (a j:ℕ) (l:ℤ):ℝ :=
 ∑' b:ℤ,cW a b* g (j+ a+1) (l+ b+3)
noncomputable def Zr8 (g:ℕ→ ℤ→ ℝ) (j:ℕ) (l:ℤ):ℝ:=∑' a:ℕ,g4 a* Zr4 g a j l
variable (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
include qa qc
lemma Zic (a j:ℕ) (l:ℤ) :
  HasSum (fun b:ℤ=>cW a b* g (j+ a+1) (l+ b+3)) (Zr4 g a j l) :=
 (Summable.of_nonneg_of_le (fun b=>mul_nonneg (Zoi a b) (qa _ _))
  (fun b=>mul_le_mul_of_nonneg_left (qc _ _) (Zoi a b))
  ((Znt a).summable.mul_right B)).hasSum
lemma Zho (a j:ℕ) (l:ℤ):0≤ Zr4 g a j l :=
 tsum_nonneg fun b=>mul_nonneg (Zoi a b) (qa _ _)
lemma Zo0 (a j:ℕ) (l:ℤ):Zr4 g a j l≤ B:=by
 have:=hasSum_le (fun b=>mul_le_mul_of_nonneg_left (qc (j+ a+1) (l+ b+3))
  (Zoi a b)) (Zic qa qc a j l) ((Znt a).mul_right B)
 linarith
lemma Zon (a j:ℕ) (l:ℤ) {c:ℝ} (hc:∀ l',c≤ g (j+ a+1) l'):c≤ Zr4 g a j l:=by
 have:=hasSum_le (fun b=>mul_le_mul_of_nonneg_left (hc (l+ b+3)) (Zoi a b))
  ((Znt a).mul_right c) (Zic qa qc a j l)
 linarith
lemma Zmg (j:ℕ) (l:ℤ):Zr4 g 0 j l= g (j+1) (l+3):=by
 unfold Zr4
 simp only [cW,ite_mul,one_mul,zero_mul]
 rw [tsum_ite_eq]; simp
lemma Zcz (a j:ℕ) (l:ℤ) :
  HasSum (fun c:ℕ=>pW' c* Zr4 g a (j+1) (l+((c+2:ℕ):ℤ))) (Zr4 g (a+1) j l):=by
 set F:ℕ→ ℤ→ ℝ:=fun c b =>
  pW' c* cW a (b-((c+2:ℕ):ℤ))* g (j+(a+1)+1) (l+ b+3) with hF
 have hu:∀ c,HasSum (F c) (pW' c* Zr4 g a (j+1) (l+((c+2:ℕ):ℤ))):=by
  intro c
  have h:=((Equiv.subRight ((c+2:ℕ):ℤ)).hasSum_iff.mpr
      (Zic qa qc a (j+1) (l+((c+2:ℕ):ℤ)))).mul_left (pW' c)
  refine Zhw h (fun b=>?_) rfl
  simp only [hF,Function.comp,Equiv.subRight_apply]
  rw [show j+1+ a+1= j+(a+1)+1 by ring,
      show l+((c+2:ℕ):ℤ)+(b-((c+2:ℕ):ℤ))+3= l+ b+3 by ring]
  ring
 have hsU:Summable fun c:ℕ=>pW' c* Zr4 g a (j+1) (l+((c+2:ℕ):ℤ)) :=
  Summable.of_nonneg_of_le (fun c=>mul_nonneg (Zl8 c) (Zho qa qc _ _ _))
      (fun c=>mul_le_mul_of_nonneg_left (Zo0 qa qc _ _ _) (Zl8 c))
      (Zk3.summable.mul_right B)
 have hsw:=Zko (F:=F) (fun c b=>mul_nonneg (mul_nonneg (Zl8 c)
  (Zoi _ _)) (qa _ _)) hu hsU.hasSum
 have e:Zr4 g (a+1) j l=∑' b,∑' c,F c b:=by
  unfold Zr4; congr 1; funext b
  rw [Zqa,← tsum_mul_right]
 rw [e,hsw.tsum_eq]; exact hsU.hasSum
lemma Zis (j:ℕ) (l:ℤ):0≤ Zr8 g j l :=
 tsum_nonneg fun a=>mul_nonneg (Zm3 a) (Zho qa qc _ _ _)
lemma Zie (j:ℕ) (l:ℤ):HasSum (fun a=>g4 a* Zr4 g a j l) (Zr8 g j l) :=
 (Zev (fun a=>Zho qa qc a j l) (fun a=>Zo0 qa qc a j l)).hasSum
lemma Zpa (j:ℕ) (l:ℤ):Zr8 g j l≤ B:=by
 have:=hasSum_le (fun a=>mul_le_mul_of_nonneg_left (Zo0 qa qc a j l) (Zm3 a))
  (Zie qa qc j l) (Zoc.mul_right B)
 linarith
theorem Zl5 (j:ℕ) (l:ℤ) :
  Zr8 g j l=1/4* g (j+1) (l+3) +
   ∑' c:ℕ,(if c=1 then 0 else Zp4 c)* Zr8 g (j+1) (l+((c+2:ℕ):ℤ)):=by
 have hs:=Zev (fun a=>Zho qa qc a j l) (fun a=>Zo0 qa qc a j l)
 rw [Zr8,hs.tsum_eq_zero_add,Zmg qa qc]
 congr 1
 · simp [g4]
 set F:ℕ→ ℕ→ ℝ:=fun a c =>
  3/4* pW' c*(g4 a* Zr4 g a (j+1) (l+((c+2:ℕ):ℤ))) with hF
 have hu:∀ a,HasSum (F a) (g4 (a+1)* Zr4 g (a+1) j l):=by
  intro a
  have h:=(Zcz qa qc a j l).mul_left (3/4* g4 a)
  refine Zhw h (fun c=>?_) (by unfold g4; ring)
  simp only [hF]; ring
 have hsw:=Zko (F:=F) (fun a c=>mul_nonneg (mul_nonneg (by norm_num)
  (Zl8 c)) (mul_nonneg (Zm3 a) (Zho qa qc _ _ _))) hu
  ((summable_nat_add_iff 1).mpr hs).hasSum
 rw [← hsw.tsum_eq]
 congr 1; funext c
 simp only [hF]
 rw [tsum_mul_left,← Zb7]; rfl
lemma Zpe {c:ℝ} (j:ℕ) (l:ℤ) (hc:∀ j' l',j < j'→ c≤ g j' l'):c≤ Zr8 g j l:=by
 have:=hasSum_le (fun a=>mul_le_mul_of_nonneg_left
  (Zon qa qc a j l (fun l'=>hc _ l' (by omega))) (Zm3 a))
  (Zoc.mul_right c) (Zie qa qc j l)
 linarith
end Zr8
lemma Zkw (j:ℕ) (l:ℤ):Zr8 (fun _ _=>(1:ℝ)) j l=1 :=
 le_antisymm (Zpa (fun _ _=>zero_le_one) (fun _ _=>le_rfl) j l)
  (Zpe (fun _ _=>zero_le_one) (fun _ _=>le_rfl) j l (fun _ _ _=>le_rfl))
theorem Zij {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {g:ℕ→ ℤ→ ℝ} {B:ℝ}
    (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (j:ℕ)
    (hQ:∀ j',j < j'→∀ l',Qf n ε ξ j' l'≤ g j' l') :
    ∀ l,Phi n ε ξ j l≤ Zr8 g j l:=by
  suffices H:∀ d j',j≤ j'→ n/2- j'= d→∀ l,Phi n ε ξ j' l≤ Zr8 g j' l from
    fun l=>H _ j le_rfl rfl l
  intro d
  induction d with
  | zero =>
    intro j' qp hd l
    rw [Zm7 ε ξ (by omega) l]
    refine Zpe qa qc j' l (fun j'' l' qfd=>?_)
    have:=hQ j'' (by omega) l'
    rwa [Zou ε ξ (by omega)] at this
  | succ d ih =>
    intro j' qp hd l
    have hjN:j' < n/2:=by omega
    have hF1:∀ l',Phi n ε ξ (j'+1) l'≤ Zr8 g (j'+1) l' :=
      fun l'=>ih _ (by omega) (by omega) l'
    rw [Zpj ε ξ hjN l,Zl5 qa qc]
    open Classical in
    have qj : ∀ c : ℕ, Zp4 c *
        (if c=1∧ Zql n ε ξ (j'+1) (l+3) then Real.exp (-ε^3) else 1) *
        Phi n ε ξ (j'+1) (l+((c+2:ℕ):ℤ)) ≤
        (if c=1 then 1/4* g (j'+1) (l+3) else 0) +
        (if c=1 then 0 else Zp4 c)* Zr8 g (j'+1) (l+((c+2:ℕ):ℤ)):=by
      intro c
      by_cases hc:c=1
      · subst hc
        have hq:=hQ (j'+1) (by omega) (l+3)
        have e : (if 1 = 1 ∧ Zql n ε ξ (j' + 1) (l + 3) then Real.exp (-ε ^ 3) else 1) *
            Phi n ε ξ (j'+1) (l+((1+2:ℕ):ℤ))= Qf n ε ξ (j'+1) (l+3):=by
          unfold Qf; push_cast; simp
        rw [mul_assoc,e,Zi7]
        simp only [if_true,zero_mul,add_zero]
        linarith
      · simp only [hc,false_and,if_false,mul_one,zero_add]
        exact mul_le_mul_of_nonneg_left (hF1 _) (Zfi c)
    have hs1:Summable fun c:ℕ=>(if c=1 then 1/4* g (j'+1) (l+3) else 0:ℝ) :=
      summable_of_ne_finset_zero (s:={1}) (fun c hc=>by simp at hc; simp [hc])
    have hs2 : Summable fun c : ℕ =>
        (if c=1 then 0 else Zp4 c)* Zr8 g (j'+1) (l+((c+2:ℕ):ℤ)):=by
      refine Summable.of_nonneg_of_le (fun c=>?_) (fun c=>?_) (Zdj.mul_right B)
      · have:=Zis qa qc (j'+1) (l+((c+2:ℕ):ℤ))
        split_ifs
        · simp
        · exact mul_nonneg (Zfi c) this
      · have h1:=Zpa qa qc (j'+1) (l+((c+2:ℕ):ℤ))
        have h0:=Zis qa qc (j'+1) (l+((c+2:ℕ):ℤ))
        have hB:0≤ B:=h0.trans h1
        split_ifs
        · simp only [zero_mul]; exact mul_nonneg (Zfi c) hB
        · exact mul_le_mul_of_nonneg_left h1 (Zfi c)
    have hsT:Summable fun c:ℕ=>Zp4 c *
        (if c=1∧ Zql n ε ξ (j'+1) (l+3) then Real.exp (-ε^3) else 1) *
        Phi n ε ξ (j'+1) (l+((c+2:ℕ):ℤ)):=by
      refine Summable.of_nonneg_of_le (fun c=>?_) (fun c=>?_) Zdj
      · have:=(Zce n hε ξ (j'+1) (l+((c+2:ℕ):ℤ))).1
        have:=Zfi c
        split_ifs <;> positivity
      · have h1:=(Zce n hε ξ (j'+1) (l+((c+2:ℕ):ℤ)))
        have:=Zfi c
        have he:Real.exp (-ε^3)≤1:=by
          rw [Real.exp_le_one_iff]; have:=pow_nonneg hε 3; linarith
        split_ifs
        · nlinarith [Real.exp_pos (-ε^3),mul_le_mul he h1.2 h1.1 zero_le_one]
        · nlinarith
    calc _≤ _:=hsT.tsum_le_tsum qj (hs1.add hs2)
      _= _:=by rw [hs1.tsum_add hs2,tsum_ite_eq]
end TaoCollatz
end Tao_Sec7Hold

section Tao_Sec7FirstPass
open Finset Filter Topology
namespace TaoCollatz
noncomputable def fpE (g:ℕ→ ℤ→ ℝ) (L:ℤ) (j:ℕ) (l:ℤ):ℝ :=
 Zr8 (fun j' l'=>if L < l' then g j' l' else if l < l' then fpE g L j' l' else 1) j l
termination_by (L- l).toNat
decreasing_by
 all_goals simp_wf
 all_goals omega
lemma Zqx (g:ℕ→ ℤ→ ℝ) (L:ℤ) (j:ℕ) (l:ℤ) :
  fpE g L j l =
      Zr8 (fun j' l'=>if L < l' then g j' l' else if l < l' then fpE g L j' l' else 1) j l:=by
 rw [fpE]
theorem Zlk {g:ℕ→ ℤ→ ℝ} {B:ℝ} (hB:1≤ B) (qa:∀ j l,0≤ g j l)
   (qc:∀ j l,g j l≤ B) (L:ℤ) :
   ∀ d:ℕ,∀ j l,(L- l).toNat= d→0≤ fpE g L j l∧ fpE g L j l≤ B:=by
 intro d
 induction d using Nat.strong_induction_on with
 | _ d ih =>
   intro j l hd
   set h:ℕ→ ℤ→ ℝ :=
     fun j' l'=>if L < l' then g j' l' else if l < l' then fpE g L j' l' else 1 with hh
   have hb:∀ j' l',0≤ h j' l'∧ h j' l'≤ B:=by
     intro j' l'
     simp only [hh]
     split_ifs with h1 h2
     · exact ⟨qa _ _,qc _ _⟩
     · exact ih (L- l').toNat (by omega) j' l' rfl
     · exact ⟨zero_le_one,hB⟩
   rw [Zqx]
   exact ⟨Zis (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) j l,
     Zpa (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) j l⟩
lemma Zle {g:ℕ→ ℤ→ ℝ} {B:ℝ} (hB:1≤ B) (qa:∀ j l,0≤ g j l)
  (qc:∀ j l,g j l≤ B) (L:ℤ) (j:ℕ) (l:ℤ):0≤ fpE g L j l :=
 (Zlk hB qa qc L _ j l rfl).1
lemma Zrc {g:ℕ→ ℤ→ ℝ} {B:ℝ} (hB:1≤ B) (qa:∀ j l,0≤ g j l)
  (qc:∀ j l,g j l≤ B) (L:ℤ) (j:ℕ) (l:ℤ):fpE g L j l≤ B :=
 (Zlk hB qa qc L _ j l rfl).2
lemma Znc (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  Qf n ε ξ j l≤ Phi n ε ξ j l:=by
 have h0:=(Zce n hε ξ j l).1
 have he:Real.exp (-ε^3)≤1:=by
  rw [Real.exp_le_one_iff]; have:=pow_nonneg hε 3; linarith
 unfold Qf; split_ifs
 · nlinarith
 · linarith
theorem Zk9 {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {g:ℕ→ ℤ→ ℝ} {B:ℝ}
    (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (L:ℤ) :
    ∀ d:ℕ,∀ j l,(L- l).toNat= d →
      (∀ j',j < j'→∀ l',L < l'→ Qf n ε ξ j' l'≤ g j' l') →
      Phi n ε ξ j l≤ fpE g L j l:=by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j l hd hQ
    set h:ℕ→ ℤ→ ℝ :=
      fun j' l'=>if L < l' then g j' l' else if l < l' then fpE g L j' l' else 1 with hh
    have hb:∀ j' l',0≤ h j' l'∧ h j' l'≤ B:=by
      intro j' l'
      simp only [hh]
      split_ifs with h1 h2
      · exact ⟨qa _ _,qc _ _⟩
      · exact ⟨Zle hB qa qc L j' l',Zrc hB qa qc L j' l'⟩
      · exact ⟨zero_le_one,hB⟩
    rw [Zqx]
    refine Zij hε ξ (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) j
      (fun j' qp l'=>?_) l
    simp only [hh]
    split_ifs with h1 h2
    · exact hQ j' qp l' h1
    · refine (Znc n hε ξ j' l').trans ?_
      exact ih (L- l').toNat (by omega) j' l' rfl
        (fun j'' qfd l'' qo0=>hQ j'' (by omega) l'' qo0)
    · exact (Zc9 n hε ξ j' l').2
end TaoCollatz
end Tao_Sec7FirstPass

section Tao_Sec7Case2Fp
open Finset Filter Topology
namespace TaoCollatz
lemma Zmh:∀ (a:ℕ) (b:ℤ),b < 2* a→ cW a b=0
   | 0,b,h=>by
     simp only [cW]; rw [if_neg (by push_cast at h; omega)]
   | a+1,b,h=>by
     rw [Zqa]
     have:∀ c:ℕ,pW' c* cW a (b-((c+2:ℕ):ℤ))=0:=fun c=>by
      rw [Zmh a _ (by push_cast at h ⊢; omega),mul_zero]
     rw [tsum_congr this,tsum_zero]
def Reg (j:ℕ) (l:ℤ) (j':ℕ) (l':ℤ):Prop:=j < j'∧ l+2*((j':ℤ)- j)+1≤ l'
lemma Reg.lt {j j':ℕ} {l l':ℤ} (h:Reg j l j' l'):l < l':=by
 obtain ⟨h1,h2⟩:=h
 have:(j:ℤ) < j':=by exact_mod_cast h1
 omega
lemma Reg.trans {j j' j'':ℕ} {l l' l'':ℤ} (h:Reg j l j' l') (h':Reg j' l' j'' l'') :
  Reg j l j'' l'':=by
 obtain ⟨h1,h2⟩:=h
 obtain ⟨h1',h2'⟩:=h'
 refine ⟨by omega,?_⟩
 have:(j:ℤ) < j':=by exact_mod_cast h1
 omega
section holdE_lin
variable {h h':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma Zfk (h0:∀ j l,0≤ h j l) (hB:∀ j l,h j l≤ B)
    (h0':∀ j l,0≤ h' j l) (qv:∀ j l,h' j l≤ B') (j:ℕ) (l:ℤ)
    (qh:∀ j' l',Reg j l j' l'→ h j' l'≤ h' j' l'):Zr8 h j l≤ Zr8 h' j l:=by
 have hH:∀ a,Zr4 h a j l≤ Zr4 h' a j l:=by
    intro a
    refine hasSum_le (fun b=>?_) (Zic h0 hB a j l) (Zic h0' qv a j l)
    by_cases hb:b < 2* a
    · rw [Zmh a b hb]; simp
    · refine mul_le_mul_of_nonneg_left (qh _ _ ⟨by omega,?_⟩) (Zoi _ _)
      push_cast; omega
 exact hasSum_le (fun a=>mul_le_mul_of_nonneg_left (hH a) (Zm3 a))
    (Zie h0 hB j l) (Zie h0' qv j l)
lemma Zd3 (h0:∀ j l,0≤ h j l) (hB:∀ j l,h j l≤ B)
  (h0':∀ j l,0≤ h' j l) (qv:∀ j l,h' j l≤ B') (j:ℕ) (l:ℤ)
  (he:∀ j' l',Reg j l j' l'→ h j' l'= h' j' l'):Zr8 h j l= Zr8 h' j l :=
 le_antisymm (Zfk h0 hB h0' qv j l fun a b hr=>(he a b hr).le)
  (Zfk h0' qv h0 hB j l fun a b hr=>(he a b hr).ge)
lemma Zmx (h0:∀ j l,0≤ h j l) (hB:∀ j l,h j l≤ B)
  (h0':∀ j l,0≤ h' j l) (qv:∀ j l,h' j l≤ B') (j:ℕ) (l:ℤ) :
  Zr8 (fun j l=>h j l+ h' j l) j l= Zr8 h j l+ Zr8 h' j l:=by
 have s0:∀ j l,0≤ h j l+ h' j l:=fun j l=>add_nonneg (h0 j l) (h0' j l)
 have sB:∀ j l,h j l+ h' j l≤ B+ B':=fun j l=>add_le_add (hB j l) (qv j l)
 have hH:∀ a,Zr4 (fun j l=>h j l+ h' j l) a j l= Zr4 h a j l+ Zr4 h' a j l:=by
  intro a
  refine (Zic s0 sB a j l).unique ?_
  have:=(Zic h0 hB a j l).add (Zic h0' qv a j l)
  simpa only [mul_add] using this
 refine (Zie s0 sB j l).unique ?_
 have:=(Zie h0 hB j l).add (Zie h0' qv j l)
 simpa only [hH,mul_add] using this
lemma Zmf (c:ℝ) (h:ℕ→ ℤ→ ℝ) (j:ℕ) (l:ℤ) :
  Zr8 (fun j l=>c* h j l) j l= c* Zr8 h j l:=by
 unfold Zr8 Zr4
 rw [← tsum_mul_left]
 congr 1; funext a
 rw [← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
 congr 1; funext b; ring
end holdE_lin
section fpE_calc
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
def Zru (L:ℤ) (j:ℕ) (l:ℤ) (j':ℕ) (l':ℤ):Prop:=L < l'∧ Reg j l j' l'
lemma Zkh (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (L:ℤ)
  (j:ℕ) (l:ℤ):0≤ fpE g L j l∧ fpE g L j l≤ B :=
 ⟨Zle hB qa qc L j l,Zrc hB qa qc L j l⟩
lemma Zeo (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (L:ℤ)
  (j:ℕ) (l:ℤ) {k:ℕ→ ℤ→ ℝ} {Bk:ℝ} (hk0:∀ j l,0≤ k j l) (hkB:∀ j l,k j l≤ Bk)
  (hk:∀ j' l',Reg j l j' l'→ k j' l'= if L < l' then g j' l' else fpE g L j' l') :
  fpE g L j l= Zr8 k j l:=by
 rw [Zqx]
 have hb:∀ j' l',0≤(if L < l' then g j' l' else if l < l' then fpE g L j' l' else 1) ∧
      (if L < l' then g j' l' else if l < l' then fpE g L j' l' else 1)≤ B:=by
  intro j' l'
  split_ifs
  · exact ⟨qa _ _,qc _ _⟩
  · exact Zkh hB qa qc L j' l'
  · exact ⟨zero_le_one,hB⟩
 refine Zd3 (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) hk0 hkB j l
  (fun j' l' hr=>?_)
 rw [hk j' l' hr,if_pos hr.lt]
theorem Zp9 (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qv:1≤ B') (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (L:ℤ) :
    ∀ j l,fpE (fun j l=>g j l+ g' j l) L j l= fpE g L j l+ fpE g' L j l:=by
  have s0:∀ j l,0≤ g j l+ g' j l:=fun j l=>add_nonneg (qa j l) (qe j l)
  have sB:∀ j l,g j l+ g' j l≤ B+ B':=fun j l=>add_le_add (qc j l) (qf j l)
  have hBB:1≤ B+ B':=by linarith
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d →
      fpE (fun j l=>g j l+ g' j l) L j l= fpE g L j l+ fpE g' L j l from
    fun j l=>H _ j l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j l hd
    set k:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else fpE g L j' l' with hk
    set k':ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g' j' l' else fpE g' L j' l' with hk'
    have kb:∀ j' l',0≤ k j' l'∧ k j' l'≤ B:=by
      intro j' l'; simp only [hk]; split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact Zkh hB qa qc L j' l'
    have kb':∀ j' l',0≤ k' j' l'∧ k' j' l'≤ B':=by
      intro j' l'; simp only [hk']; split_ifs
      · exact ⟨qe _ _,qf _ _⟩
      · exact Zkh qv qe qf L j' l'
    rw [Zeo hBB s0 sB L j l (k:=fun j' l'=>k j' l'+ k' j' l')
      (fun a b=>add_nonneg (kb a b).1 (kb' a b).1)
      (fun a b=>add_le_add (kb a b).2 (kb' a b).2) (fun j' l' hr=>?_),
      Zmx (fun a b=>(kb a b).1) (fun a b=>(kb a b).2) (fun a b=>(kb' a b).1)
        (fun a b=>(kb' a b).2),
      ← Zeo hB qa qc L j l (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
        (fun _ _ _=>rfl),
      ← Zeo qv qe qf L j l (fun a b=>(kb' a b).1) (fun a b=>(kb' a b).2)
        (fun _ _ _=>rfl)]
    simp only [hk,hk']
    split_ifs with h1
    · rfl
    · exact (ih (L- l').toNat (by have:=hr.lt; omega) j' l' rfl).symm
theorem Zpd (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) {c:ℝ}
    (hc:0≤ c) (L:ℤ):∀ j l,fpE (fun j l=>c* g j l) L j l= c* fpE g L j l:=by
  have s0:∀ j l,0≤ c* g j l:=fun j l=>mul_nonneg hc (qa j l)
  have sB:∀ j l,c* g j l≤ c* B+1:=fun j l=>by nlinarith [qc j l]
  have hcB:1≤ c* B+1:=by nlinarith
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d →
      fpE (fun j l=>c* g j l) L j l= c* fpE g L j l from fun j l=>H _ j l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j l hd
    set k:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else fpE g L j' l' with hk
    have kb:∀ j' l',0≤ k j' l'∧ k j' l'≤ B:=by
      intro j' l'; simp only [hk]; split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact Zkh hB qa qc L j' l'
    rw [Zeo hcB s0 sB L j l (k:=fun j' l'=>c* k j' l')
      (fun a b=>mul_nonneg hc (kb a b).1)
      (fun a b=>mul_le_mul_of_nonneg_left (kb a b).2 hc) (fun j' l' hr=>?_),
      Zmf,
      ← Zeo hB qa qc L j l (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
        (fun _ _ _=>rfl)]
    simp only [hk]
    split_ifs with h1
    · rfl
    · exact (ih (L- l').toNat (by have:=hr.lt; omega) j' l' rfl).symm
theorem Zpv (L:ℤ):∀ j l,fpE (fun _ _=>(1:ℝ)) L j l=1:=by
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d→ fpE (fun _ _=>(1:ℝ)) L j l=1 from
    fun j l=>H _ j l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j l hd
    rw [Zqx]
    have:(fun j' l'=>if L < l' then (1:ℝ) else if l < l' then
        fpE (fun _ _=>(1:ℝ)) L j' l' else 1)= fun _ _=>1:=by
      funext j' l'
      split_ifs with h1 h2
      · rfl
      · exact ih (L- l').toNat (by omega) j' l' rfl
      · rfl
    rw [this,Zkw]
theorem Zhu (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qv:1≤ B') (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (L:ℤ) :
    ∀ j l,(∀ j' l',Zru L j l j' l'→ g j' l'≤ g' j' l')→ fpE g L j l≤ fpE g' L j l:=by
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d →
      (∀ j' l',Zru L j l j' l'→ g j' l'≤ g' j' l')→ fpE g L j l≤ fpE g' L j l from
    fun j l=>H _ j l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j l hd qh
    set k:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else fpE g L j' l' with hk
    set k':ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g' j' l' else fpE g' L j' l' with hk'
    have kb:∀ j' l',0≤ k j' l'∧ k j' l'≤ B:=by
      intro j' l'; simp only [hk]; split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact Zkh hB qa qc L j' l'
    have kb':∀ j' l',0≤ k' j' l'∧ k' j' l'≤ B':=by
      intro j' l'; simp only [hk']; split_ifs
      · exact ⟨qe _ _,qf _ _⟩
      · exact Zkh qv qe qf L j' l'
    rw [Zeo hB qa qc L j l (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
        (fun _ _ _=>rfl),
      Zeo qv qe qf L j l (fun a b=>(kb' a b).1) (fun a b=>(kb' a b).2)
        (fun _ _ _=>rfl)]
    refine Zfk (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
      (fun a b=>(kb' a b).1) (fun a b=>(kb' a b).2) j l (fun j' l' hr=>?_)
    simp only [hk,hk']
    split_ifs with h1
    · exact qh j' l' ⟨h1,hr⟩
    · exact ih (L- l').toNat (by have:=hr.lt; omega) j' l' rfl
        (fun j'' l'' hr'=>qh j'' l'' ⟨hr'.1,hr.trans hr'.2⟩)
end fpE_calc
noncomputable def wP (c:ℕ):ℝ:=if c=1 then 0 else Zp4 c
lemma Zn4 (c:ℕ):0≤ wP c:=by
 unfold wP; split_ifs
 · rfl
 · exact Zfi c
lemma Zmw:HasSum wP (3/4):=by
 have:=Zfr.sub (hasSum_ite_eq 1 (1/4:ℝ))
 refine Zhw this (fun c=>?_) (by norm_num)
 unfold wP; split_ifs with h
 · subst h; rw [Zi7]; simp
 · simp
lemma Zeq {f:ℕ→ ℝ} {B:ℝ} (qy:∀ c,0≤ f c) (hfB:∀ c,f c≤ B) :
  Summable fun c=>wP c* f c :=
 Summable.of_nonneg_of_le (fun c=>mul_nonneg (Zn4 c) (qy c))
  (fun c=>mul_le_mul_of_nonneg_left (hfB c) (Zn4 c)) (Zmw.summable.mul_right B)
def Zq5 (g V : ℕ → ℤ → ℝ) (L : ℤ) : Prop :=
  ∀ j l,Summable (fun c:ℕ=>wP c* V (j+1) (l+((c+2:ℕ):ℤ))) ∧
    1 / 4 * (if L < l + 3 then g (j + 1) (l + 3) else V (j + 1) (l + 3)) +
      ∑' c:ℕ,wP c* V (j+1) (l+((c+2:ℕ):ℤ))≤ V j l
theorem Zdk {g V : ℕ → ℤ → ℝ} {B BV : ℝ} (hB : 1 ≤ B) (qa : ∀ j l, 0 ≤ g j l)
    (qc:∀ j l,g j l≤ B) (hV0:∀ j l,0≤ V j l) (hVB:∀ j l,V j l≤ BV) {L:ℤ}
    (hS:Zq5 g V L):∀ j l,fpE g L j l≤ V j l:=by
  set ht:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else V j' l' with hht
  set Bh:=max B BV
  have htb:∀ j' l',0≤ ht j' l'∧ ht j' l'≤ Bh:=by
    intro j' l'; simp only [hht]; split_ifs
    · exact ⟨qa _ _,le_trans (qc _ _) (le_max_left _ _)⟩
    · exact ⟨hV0 _ _,le_trans (hVB _ _) (le_max_right _ _)⟩
  have ht0:∀ j' l',0≤ ht j' l':=fun a b=>(htb a b).1
  have htB:∀ j' l',ht j' l'≤ Bh:=fun a b=>(htb a b).2
  have hBh:0≤ Bh:=le_trans (by linarith) (le_max_left B BV)
  have key : ∀ k : ℕ, ∀ j l, Zr8 ht j l - V j l ≤ (3 / 4) ^ k * Bh := by
    intro k
    induction k with
    | zero =>
      intro j l
      have:=Zpa ht0 htB j l
      have:=hV0 j l
      simp; linarith
    | succ k ih =>
      intro j l
      obtain ⟨hs,qh⟩:=hS j l
      rw [Zl5 ht0 htB]
      have hs1:Summable fun c:ℕ=>wP c* Zr8 ht (j+1) (l+((c+2:ℕ):ℤ)) :=
        Zeq (fun c=>Zis ht0 htB _ _) (fun c=>Zpa ht0 htB _ _)
      have e1 : ∑' c : ℕ, (if c = 1 then 0 else Zp4 c) *
         Zr8 ht (j+1) (l+((c+2:ℕ):ℤ)) =
         ∑' c:ℕ,wP c* Zr8 ht (j+1) (l+((c+2:ℕ):ℤ)):=rfl
      have qfg : ∑' c : ℕ, wP c * Zr8 ht (j + 1) (l + ((c + 2 : ℕ) : ℤ)) -
         ∑' c:ℕ,wP c* V (j+1) (l+((c+2:ℕ):ℤ))≤3/4*((3/4)^ k* Bh):=by
        rw [← hs1.tsum_sub hs]
        have qkq : ∀ c : ℕ, wP c * Zr8 ht (j + 1) (l + ((c + 2 : ℕ) : ℤ)) -
            wP c* V (j+1) (l+((c+2:ℕ):ℤ))≤ wP c*((3/4)^ k* Bh):=by
         intro c
         rw [← mul_sub]
         exact mul_le_mul_of_nonneg_left (ih _ _) (Zn4 c)
        calc _ ≤ ∑' c : ℕ, wP c * ((3 / 4) ^ k * Bh) :=
              (hs1.sub hs).tsum_le_tsum qkq (Zmw.summable.mul_right _)
         _= _:=by rw [tsum_mul_right,Zmw.tsum_eq]
      have e2:ht (j+1) (l+3)= if L < l+3 then g (j+1) (l+3) else V (j+1) (l+3) :=
        rfl
      rw [e1,pow_succ]
      rw [e2] at *
      linarith
  have step1 : ∀ j l, Zr8 ht j l ≤ V j l := by
    intro j l
    by_contra hcon
    push Not at hcon
    obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one (x:=(Zr8 ht j l- V j l)/(Bh+1))
      (by apply div_pos <;> linarith) (by norm_num:(3/4:ℝ) < 1)
    have h1:=key k j l
    have h2:(3/4:ℝ)^ k*(Bh+1) < Zr8 ht j l- V j l:=by
      rwa [lt_div_iff₀ (by linarith)] at hk
    have:(3/4:ℝ)^ k* Bh≤(3/4)^ k*(Bh+1):=by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d→ fpE g L j l≤ V j l from
    fun j l=>H _ j l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j l hd
    set k:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else fpE g L j' l' with hk
    have kb:∀ j' l',0≤ k j' l'∧ k j' l'≤ B:=by
      intro j' l'; simp only [hk]; split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact Zkh hB qa qc L j' l'
    rw [Zeo hB qa qc L j l (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
        (fun _ _ _=>rfl)]
    refine le_trans (Zfk (fun a b=>(kb a b).1) (fun a b=>(kb a b).2) ht0 htB j l
      (fun j' l' hr=>?_)) (step1 j l)
    simp only [hk,hht]
    split_ifs with h1
    · rfl
    · exact ih (L- l').toNat (by have:=hr.lt; omega) j' l' rfl
lemma Zla {g V₁ V₂:ℕ→ ℤ→ ℝ} {L:ℤ} (hV₁:∀ j l,0≤ V₁ j l)
   (hV₂:∀ j l,0≤ V₂ j l) (h1:Zq5 g V₁ L) (h2:Zq5 g V₂ L) :
   Zq5 g (fun j l=>min (V₁ j l) (V₂ j l)) L:=by
 intro j l
 obtain ⟨s1,l1⟩:=h1 j l
 obtain ⟨s2,l2⟩:=h2 j l
 have hs:Summable fun c:ℕ =>
      wP c* min (V₁ (j+1) (l+((c+2:ℕ):ℤ))) (V₂ (j+1) (l+((c+2:ℕ):ℤ))) :=
   Summable.of_nonneg_of_le (fun c=>mul_nonneg (Zn4 c) (le_min (hV₁ _ _) (hV₂ _ _)))
      (fun c=>mul_le_mul_of_nonneg_left (min_le_left _ _) (Zn4 c)) s1
 refine ⟨hs,le_min ?_ ?_⟩
 · refine le_trans (add_le_add ?_ (hs.tsum_le_tsum (fun c=>mul_le_mul_of_nonneg_left
      (min_le_left _ _) (Zn4 c)) s1)) l1
   split_ifs
   · rfl
   · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
 · refine le_trans (add_le_add ?_ (hs.tsum_le_tsum (fun c=>mul_le_mul_of_nonneg_left
      (min_le_right _ _) (Zn4 c)) s2)) l2
   split_ifs
   · rfl
   · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
lemma Ziv {g:ℕ→ ℤ→ ℝ} {L:ℤ} {C:ℝ} (hg:∀ j l,g j l≤ C) :
  Zq5 g (fun _ _=>C) L:=by
 intro j l
 refine ⟨Zmw.summable.mul_right C,?_⟩
 rw [tsum_mul_right,Zmw.tsum_eq]
 have:(if L < l+3 then g (j+1) (l+3) else C)≤ C:=by
  split_ifs
  · exact hg _ _
  · rfl
 linarith
lemma Zcv {z:ℝ} (hz0:0≤ z) (hz:z < 2) :
   HasSum (fun c:ℕ=>Zp4 c* z^(c+2)) ((z/(2- z))^2):=by
 set r:=z/2 with hr
 have hr0:0≤ r:=by positivity
 have hr1:r < 1:=by rw [hr]; linarith
 have hn:‖r‖ < 1:=by rw [Real.norm_of_nonneg hr0]; exact hr1
 have h1:=hasSum_coe_mul_geometric_of_norm_lt_one hn
 have h2:=hasSum_geometric_of_lt_one hr0 hr1
 have h3:=(h1.add h2).mul_left (r^2)
 refine Zhw h3 (fun c=>?_) ?_
 · unfold Zp4; rw [hr]; ring
 · have:(1:ℝ)- r≠0:=by linarith
   have h2z:(2:ℝ)- z≠0:=by linarith
   rw [hr]; field_simp; ring
end TaoCollatz
end Tao_Sec7Case2Fp

section Tao_Sec7Case2Lyap
open Finset Filter Topology
namespace TaoCollatz
lemma Zg7 {f:ℕ→ ℝ} {S:ℝ} (h:HasSum (fun c=>Zp4 c* f c) S) :
  HasSum (fun c=>wP c* f c) (S-1/4* f 1):=by
 have:=h.sub (hasSum_ite_eq 1 (1/4* f 1))
 refine Zhw this (fun c=>?_) rfl
 unfold wP; split_ifs with hc
 · subst hc; rw [Zi7]; simp
 · simp
lemma Zfw {g V:ℕ→ ℤ→ ℝ} {L:ℤ}
  (hg:∀ j l,L < l+3→ g (j+1) (l+3)≤ V (j+1) (l+3))
  (qlq:∀ j l,∃ S,HasSum (fun c:ℕ=>Zp4 c* V (j+1) (l+((c+2:ℕ):ℤ))) S ∧
      S≤ V j l):Zq5 g V L:=by
 intro j l
 obtain ⟨S,hS,hSle⟩:=qlq j l
 have hw:=Zg7 hS
 refine ⟨hw.summable,?_⟩
 rw [hw.tsum_eq]
 have e:V (j+1) (l+((1+2:ℕ):ℤ))= V (j+1) (l+3):=by norm_num
 rw [e]
 have:(if L < l+3 then g (j+1) (l+3) else V (j+1) (l+3))≤ V (j+1) (l+3):=by
  split_ifs with h
  · exact hg j l h
  · rfl
 linarith
noncomputable def VJ (ρ j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ):ℝ :=
 (51/50:ℝ)^(10*((j:ℤ)- j₀)-3*(l- l₀)-7*(ρ:ℤ))
lemma Zrj (ρ j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ):0 < VJ ρ j₀ l₀ j l:=by
 unfold VJ; positivity
lemma Zpx (ρ j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ) (c:ℕ) :
  VJ ρ j₀ l₀ (j+1) (l+((c+2:ℕ):ℤ)) =
      VJ ρ j₀ l₀ j l*((51/50:ℝ)^10*((50/51:ℝ)^3)^(c+2)):=by
 unfold VJ
 have hx:(51/50:ℝ)≠0:=by norm_num
 have e:10*(((j+1:ℕ):ℤ)- j₀)-3*(l+((c+2:ℕ):ℤ)- l₀)-7*(ρ:ℤ) =
      (10*((j:ℤ)- j₀)-3*(l- l₀)-7*(ρ:ℤ))+(10+(-3)*((c+2:ℕ):ℤ)):=by
  push_cast; ring
 rw [e,zpow_add₀ hx,zpow_add₀ hx,zpow_mul,zpow_natCast]
 congr 2
 rw [show ((50/51:ℝ)^3)=(51/50:ℝ)^(-3:ℤ) by norm_num]
lemma Zoe {g:ℕ→ ℤ→ ℝ} {L:ℤ} (ρ j₀:ℕ) (l₀:ℤ)
   (hg:∀ j l,g j l≤ VJ ρ j₀ l₀ j l):Zq5 g (VJ ρ j₀ l₀) L:=by
 refine Zfw (fun j l _=>hg _ _) (fun j l=>?_)
 set z:ℝ:=(50/51:ℝ)^3
 have hz:=Zcv (z:=z) (by positivity) (by norm_num [z])
 refine ⟨VJ ρ j₀ l₀ j l*((51/50:ℝ)^10*(z/(2- z))^2),?_,?_⟩
 · have:=(hz.mul_left ((51/50:ℝ)^10)).mul_left (VJ ρ j₀ l₀ j l)
   refine Zhw this (fun c=>?_) (by ring)
   rw [Zpx]; ring
 · have h1:(51/50:ℝ)^10*(z/(2- z))^2≤1:=by norm_num [z]
   have:=Zrj ρ j₀ l₀ j l
   nlinarith
theorem Zno {g:ℕ→ ℤ→ ℝ} (qa:∀ j l,0≤ g j l) (hg1:∀ j l,g j l≤1)
  (ρ j₀:ℕ) (l₀ L:ℤ) (hg:∀ j l,g j l≤ VJ ρ j₀ l₀ j l) :
  fpE g L j₀ l₀≤(51/50:ℝ)^(-(7*(ρ:ℤ))):=by
 have hS:=Zla (fun a b=>(Zrj ρ j₀ l₀ a b).le) (fun _ _=>zero_le_one)
  (Zoe (L:=L) ρ j₀ l₀ hg) (Ziv (C:=1) hg1)
 have:=Zdk le_rfl qa hg1 (fun a b=>le_min (Zrj ρ j₀ l₀ a b).le zero_le_one)
  (fun a b=>min_le_right _ _) hS j₀ l₀
 refine this.trans ((min_le_left _ _).trans (le_of_eq ?_))
 unfold VJ; congr 1; ring
noncomputable def VO (L:ℤ) (_j:ℕ) (l:ℤ):ℝ :=
 if L < l then 3*(26/25:ℝ)^(l- L) else 28
lemma Zrs (L:ℤ) (j:ℕ) (l:ℤ):0 < VO L j l:=by
 unfold VO; split_ifs <;> positivity
lemma Zkp (x:ℕ) :
    Summable (fun c:ℕ=>if x < c+2 then Zp4 c*(26/25:ℝ)^((c+2:ℤ)- x) else 0)
    ∧ ∑' c:ℕ,(if x < c+2 then Zp4 c*(26/25:ℝ)^((c+2:ℤ)- x) else 0) ≤
      ((x:ℝ)+1)*(1/2)^ x*(325/144):=by
  set y:ℝ:=26/25
  set F:ℕ→ ℝ:=fun c=>if x < c+2 then Zp4 c* y^((c+2:ℤ)- x) else 0 with hF
  have q6:(1:ℝ)≤ y:=by norm_num [y]
  have hF0:∀ c,0≤ F c:=fun c=>by
    simp only [hF]; split_ifs
    · exact mul_nonneg (Zfi c) (by positivity)
    · rfl
  have qkc:∀ c,F c≤ Zp4 c* y^(c+2):=fun c=>by
    simp only [hF]; split_ifs
    · apply mul_le_mul_of_nonneg_left _ (Zfi c)
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ q6 (by push_cast; omega)
    · exact mul_nonneg (Zfi c) (by positivity)
  have hFs:Summable F:=Summable.of_nonneg_of_le hF0 qkc
    (Zcv (z:=y) (by positivity) (by norm_num [y])).summable
  refine ⟨hFs,?_⟩
  set r:ℝ:=y/2
  have hr0:0≤ r:=by positivity
  have hr1:r < 1:=by norm_num [r,y]
  have hG:HasSum (fun i:ℕ=>((i+1:ℕ):ℝ)* r^(i+1)) (325/144):=by
    have h:=hasSum_coe_mul_geometric_of_norm_lt_one (r:=r)
      (by rw [Real.norm_of_nonneg hr0]; exact hr1)
    have h':=(hasSum_nat_add_iff' 1).mpr h
    simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,zero_mul,sub_zero] at h'
    have e:r/(1- r)^2=325/144:=by norm_num [r,y]
    rw [e] at h'; exact h'
  set k:=x-1
  have qfe:∀ c∈ Finset.range k,F c=0:=by
    intro c hc
    simp only [Finset.mem_range] at hc
    simp only [hF]; rw [if_neg (by omega)]
  rw [← hFs.sum_add_tsum_nat_add k,Finset.sum_eq_zero qfe,zero_add]
  have qf5:∀ n:ℕ,(1/2:ℝ)^ n* y^ n= r^ n:=by
    intro n; rw [← mul_pow]; congr 1; simp only [r]; ring
  have qh0:∀ c,x < c+2→ F c= Zp4 c* y^(c+2- x):=by
    intro c hc
    simp only [hF]; rw [if_pos hc,← zpow_natCast]
    congr 2; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hbd:∀ i:ℕ,F (i+ k)≤((x:ℝ)+1)*(1/2)^ x*(((i+1:ℕ):ℝ)* r^(i+1)):=by
    intro i
    rcases Nat.eq_zero_or_pos x with hx | hx
    · have hk0:k=0:=by simp only [k]; omega
      rw [hk0,add_zero,qh0 i (by omega)]
      unfold Zp4
      have e:((i:ℝ)+1)*(1/2)^(i+2)* y^(i+2- x)=((i+1:ℕ):ℝ)* r^(i+2):=by
        rw [hx,Nat.sub_zero,mul_assoc,qf5]; push_cast; ring
      rw [e,hx]
      simp only [Nat.cast_zero,zero_add,pow_zero,one_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le (by omega)) (by positivity)
    · have hxk:x= k+1:=by simp only [k]; omega
      rw [qh0 (i+ k) (by omega),show i+ k+2- x= i+1 by omega]
      unfold Zp4
      have e:(((i+ k:ℕ):ℝ)+1)*(1/2)^(i+ k+2)* y^(i+1) =
          ((i+ k+1:ℕ):ℝ)*((1/2)^ x* r^(i+1)):=by
        rw [show i+ k+2= x+(i+1) by omega,pow_add,← qf5]; push_cast; ring
      rw [e]
      have h3:((i+ k+1:ℕ):ℝ)≤((x:ℝ)+1)*((i+1:ℕ):ℝ):=by
        rw [hxk]; push_cast; nlinarith
      have h4:0≤(1/2:ℝ)^ x* r^(i+1):=by positivity
      nlinarith
  have hs2:Summable fun i=>F (i+ k):=(summable_nat_add_iff k).mpr hFs
  calc ∑' i,F (i+ k)≤∑' i:ℕ,((x:ℝ)+1)*(1/2)^ x*(((i+1:ℕ):ℝ)* r^(i+1)) :=
        hs2.tsum_le_tsum hbd (hG.summable.mul_left _)
    _= _:=by rw [tsum_mul_left,hG.tsum_eq]
lemma Znj {g:ℕ→ ℤ→ ℝ} {L:ℤ}
    (hg:∀ j l,L < l→ g j l≤(26/25:ℝ)^(l- L)):Zq5 g (VO L) L:=by
 set y:ℝ:=26/25
 have q6:(1:ℝ)≤ y:=by norm_num [y]
 have hpp:=Zcv (z:=y) (by positivity) (by norm_num [y])
 intro j l
 by_cases hl:L < l
 ·
    have hV:∀ c:ℕ,VO L (j+1) (l+((c+2:ℕ):ℤ)) =
        3* y^(l- L)* y^(c+2):=by
      intro c; unfold VO; rw [if_pos (by omega)]
      rw [mul_assoc,← zpow_natCast,← zpow_add₀ (by norm_num [y])]; congr 2; ring
    have hS:HasSum (fun c:ℕ=>Zp4 c* VO L (j+1) (l+((c+2:ℕ):ℤ)))
        (3* y^(l- L)*(y/(2- y))^2):=by
      refine Zhw (hpp.mul_left (3* y^(l- L))) (fun c=>?_) rfl
      rw [hV]; ring
    have hw:=Zg7 hS
    refine ⟨hw.summable,?_⟩
    rw [hw.tsum_eq,if_pos (by omega)]
    have hg3:=hg (j+1) (l+3) (by omega)
    have e3:(y:ℝ)^(l+3- L)= y^(l- L)* y^3:=by
      rw [← zpow_natCast,← zpow_add₀ (by norm_num [y])]; congr 1; push_cast; ring
    have e1:VO L (j+1) (l+((1+2:ℕ):ℤ))=3* y^(l- L)* y^3:=by
      rw [hV]
    rw [e1]
    have qb1:VO L j l=3* y^(l- L):=by unfold VO; rw [if_pos hl]
    rw [qb1]
    have hp:0 < (y:ℝ)^(l- L):=by positivity
    have num:1/4* y^3+3*((y/(2- y))^2-1/4* y^3)≤3:=by norm_num [y]
    rw [e3] at hg3
    have hm:=mul_le_mul_of_nonneg_left num hp.le
    calc 1/4* g (j+1) (l+3)+(3* y^(l- L)*(y/(2- y))^2 -
          1/4*(3* y^(l- L)* y^3))
        ≤ 1/4*(y^(l- L)* y^3)+(3* y^(l- L)*(y/(2- y))^2 -
          1/4*(3* y^(l- L)* y^3)) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hg3 (by norm_num)) _
      _= y^(l- L)*(1/4* y^3+3*((y/(2- y))^2-1/4* y^3)):=by ring
      _≤ y^(l- L)*3:=hm
      _=3* y^(l- L):=by ring
 ·
    push Not at hl
    obtain ⟨x,hx⟩:∃ x:ℕ,L= l+ x:=⟨(L- l).toNat,by omega⟩
    set F:ℕ→ ℝ:=fun c=>if x < c+2 then Zp4 c* y^((c+2:ℤ)- x) else 0
      with hF
    obtain ⟨hFs,qkc⟩:=Zkp x
    set I:ℕ→ ℝ:=fun c=>if c+2≤ x then Zp4 c else 0 with hI
    have hI0:∀ c,0≤ I c:=fun c=>by simp only [hI]; split_ifs
                                   · exact Zfi c
                                   · rfl
    have hIs:Summable I:=Summable.of_nonneg_of_le hI0 (fun c=>by
      simp only [hI]; split_ifs
      · rfl
      · exact Zfi c) Zdj
    have hJs:Summable fun c:ℕ=>if c= x then Zp4 c else 0 :=
      summable_of_ne_finset_zero (s:={x}) (fun c hc=>by simp at hc; simp [hc])
    have hIJ:∑' c,I c+ Zp4 x≤1:=by
      have h1:∑' c,(I c+ if c= x then Zp4 c else 0)≤∑' c,Zp4 c :=
        (hIs.add hJs).tsum_le_tsum (fun c=>by
          simp only [hI]; split_ifs with h1 h2 <;> [omega; simp; simp; simpa using Zfi c])
          Zdj
      rw [hIs.tsum_add hJs,tsum_ite_eq,Zfr.tsum_eq] at h1
      exact h1
    have hV:∀ c:ℕ,Zp4 c* VO L (j+1) (l+((c+2:ℕ):ℤ))=28* I c+3* F c:=by
      intro c
      simp only [VO,hI,hF]
      by_cases hc:x < c+2
      · rw [if_pos (by omega),if_neg (by omega),if_pos hc]
        have:l+((c+2:ℕ):ℤ)- L=(c+2:ℤ)- x:=by rw [hx]; push_cast; ring
        rw [this]; ring
      · rw [if_neg (by omega),if_pos (by omega),if_neg hc]; ring
    have hS:HasSum (fun c:ℕ=>Zp4 c* VO L (j+1) (l+((c+2:ℕ):ℤ)))
        (28*∑' c,I c+3*∑' c,F c):=by
      have:=(hIs.hasSum.mul_left 28).add (hFs.hasSum.mul_left 3)
      exact Zhw this (fun c=>(hV c).symm) rfl
    have hw:=Zg7 hS
    refine ⟨hw.summable,?_⟩
    rw [hw.tsum_eq]
    have qb1:VO L j l=28:=by unfold VO; rw [if_neg (by omega)]
    rw [qb1]
    have e1:VO L (j+1) (l+((1+2:ℕ):ℤ))= VO L (j+1) (l+3):=by norm_num
    rw [e1]
    have q4:(if L < l+3 then g (j+1) (l+3) else VO L (j+1) (l+3)) ≤
        VO L (j+1) (l+3):=by
      split_ifs with h
      · refine (hg _ _ h).trans ?_
        unfold VO; rw [if_pos h]
        have:(0:ℝ) < y^(l+3- L):=by positivity
        linarith
      · rfl
    have hpx:Zp4 x=((x:ℝ)+1)*(1/2)^ x*(1/4):=by
      unfold Zp4; rw [pow_add]; norm_num; ring
    have qd:0≤((x:ℝ)+1)*(1/2)^ x:=by positivity
    nlinarith
theorem Zgy {g:ℕ→ ℤ→ ℝ} {T:ℝ} (qa:∀ j l,0≤ g j l)
  (hgT:∀ j l,g j l≤ T) {L:ℤ} (hg:∀ j l,L < l→ g j l≤(26/25:ℝ)^(l- L)) :
  ∀ j l,l≤ L→ fpE g L j l≤28:=by
 set B:=max T 1
 have hB:1≤ B:=le_max_right _ _
 have qc:∀ j l,g j l≤ B:=fun j l=>(hgT j l).trans (le_max_left _ _)
 have h28:(0:ℝ)≤28* B:=by positivity
 have hS:=Zla (fun a b=>(Zrs L a b).le) (fun _ _=>h28) (Znj hg)
  (Ziv (C:=28* B) (fun j l=>by nlinarith [qc j l]))
 intro j l hl
 have:=Zdk hB qa qc (fun a b=>le_min (Zrs L a b).le h28)
  (fun a b=>min_le_right _ _) hS j l
 refine this.trans ((min_le_left _ _).trans (le_of_eq ?_))
 unfold VO; rw [if_neg (by omega)]
end TaoCollatz
end Tao_Sec7Case2Lyap

section Tao_Sec7Case2Num
open Finset Filter Topology Real
namespace TaoCollatz
noncomputable def Gf (z:ℝ):ℝ:=1/4/(1-3/4* z)
lemma Zhd {z:ℝ} (hz0:0≤ z) (hz:z < 4/3) :
  HasSum (fun i=>g4 i* z^ i) (Gf z):=by
 have h:=(hasSum_geometric_of_lt_one (by positivity:(0:ℝ)≤3/4* z)
  (by linarith)).mul_left (1/4)
 refine Zhw h (fun i=>?_) ?_
 · unfold g4; rw [mul_pow]; ring
 · unfold Gf; ring
lemma Zqz {z:ℝ} (hz:z < 4/3):0 < Gf z:=by
 unfold Gf; apply div_pos (by norm_num); linarith
lemma Zog {A M:ℝ} (hA:0 < A) (hM:1≤ M) {t:ℝ} (ht:1≤ t) {Z:ℝ}
   (hZ:2* t≤ Z) {y:ℝ} (hy:1≤ y) :
   (M/ max (M- t) 1)^ A≤ Real.exp (A* Z/ M)+ M^ A* y^(Z- M):=by
 have qq:0 < M:=by linarith
 have hmx:1≤ max (M- t) 1:=le_max_right _ _
 have e0:0≤ Real.exp (A* Z/ M):=(Real.exp_pos _).le
 have p0:0≤ M^ A* y^(Z- M):=by positivity
 by_cases h2:2* t≤ M
 · have hma:max (M- t) 1= M- t:=max_eq_left (by linarith)
   rw [hma]
   have qd:0 < M- t:=by linarith
   have h1:M/(M- t)≤1+2* t/ M:=by
      rw [div_le_iff₀ qd]
      have:(1+2* t/ M)*(M- t)= M+ t*(M-2* t)/ M:=by field_simp; ring
      rw [this]
      have:0≤ t*(M-2* t)/ M:=div_nonneg (by nlinarith) qq.le
      linarith
   have h3:(M/(M- t))^ A≤(1+2* t/ M)^ A :=
      Real.rpow_le_rpow (by positivity) h1 hA.le
   have h4:(1+2* t/ M)^ A≤ Real.exp (2* t/ M)^ A:=by
      apply Real.rpow_le_rpow (by positivity) _ hA.le
      linarith [Real.add_one_le_exp (2* t/ M)]
   rw [← Real.exp_mul] at h4
   have h5:Real.exp (2* t/ M* A)≤ Real.exp (A* Z/ M):=by
      rw [Real.exp_le_exp,div_mul_eq_mul_div,mul_comm A Z]
      exact div_le_div_of_nonneg_right (by nlinarith) qq.le
   linarith
 · push Not at h2
   have hq:M/ max (M- t) 1≤ M:=div_le_self qq.le hmx
   have h3:(M/ max (M- t) 1)^ A≤ M^ A :=
      Real.rpow_le_rpow (by positivity) hq hA.le
   have h4:(1:ℝ)≤ y^(Z- M):=Real.one_le_rpow hy (by linarith)
   have:M^ A≤ M^ A* y^(Z- M):=by
      have:=Real.rpow_pos_of_pos qq A
      nlinarith
   linarith
lemma Zr3 {u y:ℝ} (hu:1≤ u) (huy:u≤ y) (hy:1 < y) (o:ℕ) :
  u^ o≤1+(u-1)/(y-1)* y^ o:=by
 have h1:u^ o-1=(∑ i∈ range o,u^ i)*(u-1):=(geom_sum_mul u o).symm
 have h2:y^ o-1=(∑ i∈ range o,y^ i)*(y-1):=(geom_sum_mul y o).symm
 have h3:∑ i∈ range o,u^ i≤∑ i∈ range o,y^ i :=
  Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (by linarith) huy i
 have q6:0 < y-1:=by linarith
 have h4:(u-1)/(y-1)* y^ o=(u-1)*(∑ i∈ range o,y^ i)+(u-1)/(y-1):=by
  have:y^ o=(∑ i∈ range o,y^ i)*(y-1)+1:=by linarith
  rw [this]; field_simp
 have h5:0≤(u-1)/(y-1):=div_nonneg (by linarith) q6.le
 rw [h4]
 nlinarith
noncomputable def alC (A M s:ℝ):ℝ:=Real.exp (A*(s+1)/ M)* Gf (Real.exp (2* A/ M))
noncomputable def beC (A M s:ℝ):ℝ :=
 alC A M s*(Real.exp (A/ M)-1)/(26/25-1) +
  M^ A*(26/25:ℝ)^(s+1- M)* Gf ((26/25)^2)
lemma Zbx:Tendsto (fun M:ℝ=>(Real.log M^2)⁻¹) atTop (𝓝 0) :=
 tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num:(2:ℕ)≠0)).comp
  Real.tendsto_log_atTop)
theorem Zgo {A κ:ℝ} (hA:0 < A) (hκ:0 < κ) :
  ∃ M₁:ℝ,∀ M:ℝ,M₁≤ M→1≤ M∧ Real.exp (2* A/ M) < 4/3 ∧
    Real.exp (A/ M)≤26/25∧∀ s:ℝ,0≤ s→ s≤ M/ Real.log M^2 →
        0 < beC A M s∧ alC A M s+28* beC A M s≤1+ κ:=by
 set y:ℝ:=26/25
 have q6:(1:ℝ) < y:=by norm_num [y]
 have hly:0 < Real.log y:=Real.log_pos q6
 set σ:ℝ→ ℝ:=fun M=>M/ Real.log M^2 with hσ
 have Zst:Tendsto (fun M:ℝ=>M⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
 have h1:Tendsto (fun M:ℝ=>A*(σ M+1)/ M) atTop (𝓝 0):=by
  have:Tendsto (fun M:ℝ=>A*((Real.log M^2)⁻¹+ M⁻¹)) atTop (𝓝 (A*(0+0))) :=
    (Zbx.add Zst).const_mul A
  simp only [add_zero,mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  simp only [hσ]; field_simp
 have qhn:Tendsto (fun M:ℝ=>Real.exp (A*(σ M+1)/ M)) atTop (𝓝 1):=by
  have:=(Real.continuous_exp.tendsto 0).comp h1; rwa [Real.exp_zero] at this
 have h2A:Tendsto (fun M:ℝ=>Real.exp (2* A/ M)) atTop (𝓝 1):=by
  have h:Tendsto (fun M:ℝ=>2* A* M⁻¹) atTop (𝓝 (2* A*0)):=Zst.const_mul _
  rw [mul_zero] at h
  have:=(Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at this
  exact this.congr (fun M=>by simp [div_eq_mul_inv])
 have hA1:Tendsto (fun M:ℝ=>Real.exp (A/ M)) atTop (𝓝 1):=by
  have h:Tendsto (fun M:ℝ=>A* M⁻¹) atTop (𝓝 (A*0)):=Zst.const_mul _
  rw [mul_zero] at h
  have:=(Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at this
  exact this.congr (fun M=>by simp [div_eq_mul_inv])
 have hG:Tendsto (fun M:ℝ=>Gf (Real.exp (2* A/ M))) atTop (𝓝 1):=by
  have:Tendsto (fun M:ℝ=>1/4/(1-3/4* Real.exp (2* A/ M))) atTop
        (𝓝 (1/4/(1-3/4*1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (h2A.const_mul _)) (by norm_num)
  norm_num at this ⊢
  exact this
 have hal:Tendsto (fun M=>alC A M (σ M)) atTop (𝓝 1):=by
  have:=qhn.mul hG; rw [mul_one] at this; exact this
 have q3:Tendsto (fun M:ℝ=>y*(M^ A* Real.exp (-(Real.log y/2)* M))) atTop
    (𝓝 0):=by
  have:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A (Real.log y/2)
    (by positivity)).const_mul y
  rwa [mul_zero] at this
 have qp2:∀ᶠ M in atTop,σ M+1- M≤1- M/2:=by
  have hl:∀ᶠ M:ℝ in atTop,2≤ Real.log M^2 :=
    ((tendsto_pow_atTop (by norm_num:(2:ℕ)≠0)).comp Real.tendsto_log_atTop).eventually
        (eventually_ge_atTop 2)
  filter_upwards [hl,eventually_gt_atTop (0:ℝ)] with M hM qq
  simp only [hσ]
  have:M/ Real.log M^2≤ M/2:=div_le_div_of_nonneg_left qq.le (by norm_num) hM
  linarith
 have qj:Tendsto (fun M:ℝ=>M^ A* y^(σ M+1- M)) atTop (𝓝 0):=by
  refine squeeze_zero' ?_ ?_ q3
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
    positivity
  · filter_upwards [qp2,eventually_gt_atTop (0:ℝ)] with M hM qq
    have h1:y^(σ M+1- M)≤ y^(1- M/2) :=
        Real.rpow_le_rpow_of_exponent_le q6.le hM
    have h2:y^(1- M/2)= y* Real.exp (-(Real.log y/2)* M):=by
        rw [Real.rpow_sub (by norm_num [y]),Real.rpow_one,Real.rpow_def_of_pos (by norm_num [y])]
        rw [div_eq_mul_inv,← Real.exp_neg]; congr 1; ring_nf
    rw [h2] at h1
    have:=Real.rpow_pos_of_pos qq A
    nlinarith
 have hbe:Tendsto (fun M=>beC A M (σ M)) atTop (𝓝 0):=by
  have:=((hal.mul (hA1.sub (tendsto_const_nhds (x:=(1:ℝ))))).div_const (26/25-1)).add
    (qj.mul_const (Gf ((26/25)^2)))
  simp only [sub_self,mul_zero,zero_div,zero_mul,add_zero] at this
  exact this
 have hf:Tendsto (fun M=>alC A M (σ M)+28* beC A M (σ M)) atTop (𝓝 1):=by
  have:=hal.add (hbe.const_mul 28); rwa [mul_zero,add_zero] at this
 have ev:=(((hf.eventually (gt_mem_nhds (show (1:ℝ) < 1+ κ by linarith))).and
  (h2A.eventually (gt_mem_nhds (show (1:ℝ) < 4/3 by norm_num)))).and
  (hA1.eventually (ge_mem_nhds (show (1:ℝ) < 26/25 by norm_num)))).and
  (eventually_ge_atTop (1:ℝ))
 obtain ⟨M₁,hM₁⟩:=eventually_atTop.1 ev
 refine ⟨M₁,fun M hM=>?_⟩
 obtain ⟨⟨⟨hfM,h43⟩,hyM⟩,hM1⟩:=hM₁ M hM
 refine ⟨hM1,h43,hyM,fun s qn hsσ=>?_⟩
 have qq:0 < M:=by linarith
 have hGp:=Zqz h43
 have hGy:0 < Gf ((26/25:ℝ)^2):=Zqz (by norm_num)
 have heA:1≤ Real.exp (A/ M):=Real.one_le_exp (by positivity)
 have qgs:alC A M s≤ alC A M (σ M):=by
  unfold alC
  apply mul_le_mul_of_nonneg_right _ hGp.le
  rw [Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ qq.le
  exact mul_le_mul_of_nonneg_left (by simp only [hσ]; linarith) hA.le
 have qpg:0 < alC A M s:=mul_pos (Real.exp_pos _) hGp
 have hmono_be:beC A M s≤ beC A M (σ M):=by
  unfold beC
  have hx:0≤(Real.exp (A/ M)-1)/(26/25-1):=div_nonneg (by linarith) (by norm_num)
  have e1:∀ s',alC A M s'*(Real.exp (A/ M)-1)/(26/25-1) =
        alC A M s'*((Real.exp (A/ M)-1)/(26/25-1)):=fun s'=>by ring
  rw [e1,e1]
  have h2:(26/25:ℝ)^(s+1- M)≤(26/25:ℝ)^(σ M+1- M) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp only [hσ]; linarith)
  have hMA:0 < M^ A:=Real.rpow_pos_of_pos qq A
  have:=mul_le_mul_of_nonneg_left h2 hMA.le
  have:=mul_le_mul_of_nonneg_right qgs hx
  nlinarith
 have qps:0 < beC A M s:=by
  unfold beC
  have:0≤ alC A M s*(Real.exp (A/ M)-1)/(26/25-1) :=
    div_nonneg (mul_nonneg qpg.le (by linarith)) (by norm_num)
  have:0 < M^ A*(26/25:ℝ)^(s+1- M)* Gf ((26/25)^2):=by positivity
  linarith
 refine ⟨qps,?_⟩
 linarith
end TaoCollatz
end Tao_Sec7Case2Num

section Tao_Sec7Case2
open Finset Filter Topology
namespace TaoCollatz
section geometry
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
lemma Za7 {k b:ℕ} (h:10* k≤3* b):9^ k≤2^ b:=by
 have h1:(9^ k)^3≤(2^ b)^3:=by
  rw [← pow_mul,← pow_mul]
  calc 9^(k*3)=729^ k:=by rw [pow_mul']; norm_num
      _≤1024^ k:=Nat.pow_le_pow_left (by norm_num) k
      _=2^(10* k):=by rw [pow_mul]; norm_num
      _≤2^(b*3):=Nat.pow_le_pow_right (by norm_num) (by omega)
 exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1
theorem Zl2 (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) {ρ:ℕ} (hρ:1≤ ρ)
  (qi:(18:ℝ)^ ρ* ε≤1/100) {j:ℕ} {l:ℤ} (hp:Blk n ε ξ j l) {j':ℕ} {l':ℤ}
  (qp:j < j') (hl1:(Znq n ε ξ (j,l)).2 < l')
  (hl2:l'≤(Znq n ε ξ (j,l)).2+ ρ)
  (hJ:¬ ((7* ρ:ℤ)≤10*((j':ℤ)- j)-3*(l'- l))):Zql n ε ξ j' l':=by
 have hε:ε≤1/4:=by
  have:(1:ℝ)≤18^ ρ:=one_le_pow₀ (by norm_num)
  nlinarith
 obtain ⟨hc, -, -⟩:=Za3 hn hξ qb hε (p:=(j,l)) hp
 set c:=Znq n ε ξ (j,l) with qc9
 obtain ⟨a0,b0,qb0,qz⟩:=Zck hn hξ qb hρ qi (p:=(j,l)) hp
 rw [← qc9] at qb0 qz
 simp only [Prod.mk.injEq] at qb0
 obtain ⟨hja,hlb⟩:=qb0
 obtain ⟨a,rfl⟩:∃ a:ℕ,j'= j+ a:=⟨j'- j,by omega⟩
 set d:=min a ρ with hd
 have hda:d≤ a:=min_le_left _ _
 have hdρ:d≤ ρ:=min_le_right _ _
 have h9:9^(a- d)≤2^ b0:=by
  rcases le_or_gt a ρ with h | h
  · rw [show a- d=0 by omega]; exact Nat.one_le_two_pow
  · apply Za7
    have:d= ρ:=by omega
    push_cast at hJ
    omega
 have hq':InT n ε ξ c (c.1+(a0+(a- d)),c.2-(0:ℕ)):=by
  refine ⟨a0+(a- d),0,rfl,le_trans ?_ qz⟩
  have hnb:=Zny n ξ c.1 c.2
  have h9':((9^(a- d):ℕ):ℝ)≤((2^ b0:ℕ):ℝ):=by exact_mod_cast h9
  push_cast at h9' ⊢
  try rw [mul_one]
  try rw [pow_add]
  have:(0:ℝ)≤9^ a0:=by positivity
  have:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9' this) hnb
  linarith
 have qb9:=(Zqe hn hξ qb qi hc hq').2
 simp only at qb9
 have hj1:1≤ j:=hp.1
 have hcl:¬ InT n ε ξ c (j+ a,l'):=by
  rintro ⟨a1,b1,he, -⟩
  simp only [Prod.mk.injEq] at he
  omega
 have hw:=Zmc hc qb qi (q:=(j+ a,l')) (by simp only; omega)
  (by simp only; omega) hcl ⟨_,hq',by simp only; push_cast; rw [abs_le]; constructor <;> omega,
    by simp only; push_cast; rw [abs_le]; constructor <;> omega⟩
 exact Zjo.mpr ⟨by omega,by omega,hw⟩
end geometry
section whiteprob
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
open Classical in
theorem Zlj (hn : 1 ≤ n) (hξ : ¬ 3 ∣ ξ.val) (qb : 0 < ε) {ρ : ℕ} (hρ : 121 ≤ ρ)
    (qi:(18:ℝ)^ ρ* ε≤1/100) {j:ℕ} {l:ℤ} (hp:Blk n ε ξ j l) :
    1 / 2 ≤ fpE (fun j' l' => if Zql n ε ξ j' l' then (1 : ℝ) else 0)
      (Znq n ε ξ (j,l)).2 j l:=by
  set L:=(Znq n ε ξ (j,l)).2 with hL
  have hρ1:1≤ ρ:=by omega
  obtain ⟨a0,b0,qb0, -⟩:=Zck hn hξ qb hρ1 qi (p:=(j,l)) hp
  simp only [Prod.mk.injEq] at qb0
  have hlL:l≤ L:=by rw [hL]; omega
  set y:ℝ:=26/25 with hy
  have q6:(1:ℝ)≤ y:=by norm_num [y]
  set E:ℕ→ ℤ→ ℝ:=fun j' l'=>if Zql n ε ξ j' l' then (1:ℝ) else 0 with hE
  set Y:ℕ→ ℤ→ ℝ:=fun j' l'=>min (y^(l'- L)) (y^ ρ) with hY
  set Jf : ℕ → ℤ → ℝ := fun j' l' =>
    if (7* ρ:ℤ)≤10*((j':ℤ)- j)-3*(l'- l) then (1:ℝ) else 0 with hJf
  set c:ℝ:=(y^ ρ)⁻¹ with hc
  have hyρ:(0:ℝ) < y^ ρ:=by positivity
  have qt:0≤ c:=by positivity
  have hE0:∀ a b,0≤ E a b:=fun a b=>by simp only [hE]; split_ifs <;> norm_num
  have hE1:∀ a b,E a b≤1:=fun a b=>by simp only [hE]; split_ifs <;> norm_num
  have hJ0:∀ a b,0≤ Jf a b:=fun a b=>by simp only [hJf]; split_ifs <;> norm_num
  have hJ1:∀ a b,Jf a b≤1:=fun a b=>by simp only [hJf]; split_ifs <;> norm_num
  have hY0:∀ a b,0≤ Y a b:=fun a b=>le_min (by positivity) hyρ.le
  have hYT:∀ a b,Y a b≤ y^ ρ:=fun a b=>min_le_right _ _
  have qpf:1≤ y^ ρ:=one_le_pow₀ q6
  have qdv:∀ a b,0≤ c* Y a b:=fun a b=>mul_nonneg qt (hY0 a b)
  have qgu:∀ a b,c* Y a b≤1:=fun a b=>by
    have:=mul_le_mul_of_nonneg_left (hYT a b) qt
    rwa [hc,inv_mul_cancel₀ hyρ.ne'] at this
  have qdx : fpE (fun _ _ => (1 : ℝ)) L j l ≤
      fpE (fun j' l'=>E j' l'+(c* Y j' l'+ Jf j' l')) L j l:=by
    refine Zhu le_rfl (fun _ _=>zero_le_one) (fun _ _=>le_rfl)
      (by norm_num:(1:ℝ)≤3) (fun a b=>add_nonneg (hE0 a b) (add_nonneg (qdv a b) (hJ0 a b)))
      (fun a b=>by linarith [hE1 a b,qgu a b,hJ1 a b]) L j l (fun j' l' hr=>?_)
    obtain ⟨hl',qp, -⟩:=hr
    by_cases hJ:(7* ρ:ℤ)≤10*((j':ℤ)- j)-3*(l'- l)
    · have:Jf j' l'=1:=by simp only [hJf]; rw [if_pos hJ]
      linarith [hE0 j' l',qdv j' l']
    · by_cases ho:l'≤ L+ ρ
      · have hw:=Zl2 hn hξ qb hρ1 qi hp qp hl' ho hJ
        have:E j' l'=1:=by simp only [hE]; rw [if_pos hw]
        linarith [qdv j' l',hJ0 j' l']
      · push Not at ho
        have h1:y^ ρ≤ y^(l'- L):=by
         rw [← zpow_natCast]; exact zpow_le_zpow_right₀ q6 (by omega)
        have:c* Y j' l'=1:=by
         simp only [hY]; rw [min_eq_right h1,hc,inv_mul_cancel₀ hyρ.ne']
        linarith [hE0 j' l',hJ0 j' l']
  rw [Zpv,Zp9 le_rfl hE0 hE1 (by norm_num:(1:ℝ)≤2)
      (fun a b=>add_nonneg (qdv a b) (hJ0 a b)) (fun a b=>by linarith [qgu a b,hJ1 a b]),
    Zp9 le_rfl qdv qgu le_rfl hJ0 hJ1,Zpd qpf hY0 hYT qt] at qdx
  have hYb:fpE Y L j l≤28 :=
    Zgy hY0 hYT (fun _ _ _=>min_le_left _ _) j l hlL
  have hJb:fpE Jf L j l≤(51/50:ℝ)^(-(7*(ρ:ℤ))):=by
    refine Zno hJ0 hJ1 ρ j l L (fun j' l'=>?_)
    simp only [hJf]; split_ifs with h
    · unfold VJ; exact one_le_zpow₀ (by norm_num) (by omega)
    · exact (Zrj _ _ _ _ _).le
  have hn1:c*28≤1/4:=by
    have:(112:ℝ)≤ y^ ρ:=le_trans (by norm_num [y]) (pow_le_pow_right₀ q6 hρ)
    rw [hc,inv_mul_le_iff₀ hyρ]; linarith
  have hn2 : (51 / 50 : ℝ) ^ (-(7 * (ρ : ℤ))) ≤ 1 / 4 := by
    rw [zpow_neg,show (7*(ρ:ℤ))=((7* ρ:ℕ):ℤ) by push_cast; ring,zpow_natCast]
    have:(4:ℝ)≤(51/50)^(7* ρ) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega:80≤7* ρ))
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have:=mul_le_mul_of_nonneg_left hYb qt
  linarith
end whiteprob
lemma Zoj {A M s:ℝ} (hA:0 < A) (hM:1≤ M) (h43:Real.exp (2* A/ M) < 4/3)
    (hyM:Real.exp (A/ M)≤26/25) {a o:ℕ} (hao:2*(a:ℝ)+1≤ s+ o) :
    Summable (fun i:ℕ=>g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A) ∧
    ∑' i:ℕ,g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A ≤
      alC A M s+ beC A M s*(26/25:ℝ)^ o:=by
   set y:ℝ:=26/25 with hy
   have q6:(1:ℝ) < y:=by norm_num [y]
   have hy0:(0:ℝ) < y:=by norm_num [y]
   have qq:0 < M:=by linarith
   set u:=Real.exp (A/ M) with hu
   set z:=Real.exp (2* A/ M) with hz
   have hu1:1≤ u:=Real.one_le_exp (by positivity)
   set P1:ℝ:=Real.exp (A*(s+1)/ M)* u^ o
   set P2:ℝ:=M^ A* y^(s+1- M)* y^ o
   have hG1:=Zhd (z:=z) (by positivity) h43
   have hG2:=Zhd (z:=y^2) (by positivity) (by norm_num [y])
   have hP:HasSum (fun i:ℕ=>g4 i*(P1* z^ i+ P2*(y^2)^ i))
      (P1* Gf z+ P2* Gf (y^2)):=by
    refine Zhw ((hG1.mul_left P1).add (hG2.mul_left P2)) (fun i=>by ring) rfl
   have qj:∀ i:ℕ,g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A ≤
      g4 i*(P1* z^ i+ P2*(y^2)^ i):=by
    intro i
    apply mul_le_mul_of_nonneg_left _ (Zm3 i)
    have hrb:=Zog hA hM (t:=((a+ i+1:ℕ):ℝ)) (by push_cast; linarith)
      (Z:=s+ o+2* i+1) (by push_cast; linarith) q6.le
    refine hrb.trans (le_of_eq ?_)
    congr 1
    · simp only [P1,hu,hz]
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      congr 1; field_simp; ring
    · simp only [P2]
      have e:s+ o+2* i+1- M=(s+1- M)+((2* i:ℕ):ℝ)+(o:ℝ):=by
         push_cast; ring
      rw [e,Real.rpow_add hy0,Real.rpow_add hy0,Real.rpow_natCast,Real.rpow_natCast,
         pow_mul]
      ring
   have qn:Summable fun i:ℕ=>g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A :=
    Summable.of_nonneg_of_le (fun i=>mul_nonneg (Zm3 i) (by positivity)) qj hP.summable
   refine ⟨qn,(qn.tsum_le_tsum qj hP.summable).trans ?_⟩
   rw [hP.tsum_eq]
   have hch:=Zr3 hu1 hyM q6 o
   have qor:=Zqz h43
   have hE:0 < Real.exp (A*(s+1)/ M):=Real.exp_pos _
   have:P1* Gf z≤ alC A M s+ alC A M s*(u-1)/(y-1)* y^ o:=by
    simp only [P1,alC]
    rw [← hz]
    have:=mul_le_mul_of_nonneg_left hch (mul_pos hE qor).le
    calc Real.exp (A*(s+1)/ M)* u^ o* Gf z
         = Real.exp (A*(s+1)/ M)* Gf z* u^ o:=by ring
      _≤ Real.exp (A*(s+1)/ M)* Gf z*(1+(u-1)/(y-1)* y^ o):=this
      _= _:=by ring
   have e2:beC A M s* y^ o= alC A M s*(u-1)/(y-1)* y^ o+ P2* Gf (y^2):=by
    simp only [beC,P2]; ring
   rw [e2]; linarith
set_option maxHeartbeats 1000000 in
theorem Zrt {ε : ℝ} (qb : 0 < ε) (qi : (18 : ℝ) ^ 121 * ε ≤ 1 / 100) : Zsg ε := by
  classical
  intro A hA
  set κ:=1- Real.exp (-ε^3) with qid
  have hκ:0 < κ:=by
    have:Real.exp (-ε^3) < 1:=Real.exp_lt_one_iff.mpr (by have:=pow_pos qb 3; linarith)
    linarith
  obtain ⟨M₁,hM₁⟩:=Zgo hA (κ:=κ/2) (by positivity)
  refine ⟨⌈M₁⌉₊,fun n hn ξ hξ m hm qr K hK l hj hP=>?_⟩
  obtain ⟨hB,hs⟩:=hP
  set j:=n/2-(m+1) with qe3
  set M:ℝ:=(m:ℝ)+1 with qa0
  have hMM:M₁≤ M:=by
    have h1:=Nat.le_ceil M₁
    have h2:((⌈M₁⌉₊:ℕ):ℝ)≤ m:=by exact_mod_cast hm
    linarith
  obtain ⟨hM1,h43,hyM,qds⟩:=hM₁ M hMM
  have qq:0 < M:=by linarith
  set L:=(Znq n ε ξ (j,l)).2 with hL
  obtain ⟨a0,b0,qb0, -⟩:=Zck hn hξ qb (by norm_num:1≤121) qi
    (p:=(j,l)) hB
  simp only [Prod.mk.injEq] at qb0
  have hlb:l= L- b0:=by rw [hL]; omega
  have qo3:Zsa n ε ξ j l= b0:=by unfold Zsa; rw [← hL]; omega
  set s:ℝ:=(b0:ℝ) with qa1
  have hsσ:s≤ M/ Real.log M^2:=by
    have:=hs; rw [qo3] at this; push_cast at this; exact this
  obtain ⟨hβ,qa4⟩:=qds s (Nat.cast_nonneg _) hsσ
  set α:=alC A M s with hα
  set β:=beC A M s with hβdef
  have hK1:=Zc8 hK
  have qz:0≤ K:=by linarith
  have qcp : ∀ j', 0 < mw n j' ^ (-A) ∧ mw n j' ^ (-A) ≤ 1 := fun j' =>
    ⟨Real.rpow_pos_of_pos (Zqw n j') _,
      Real.rpow_le_one_of_one_le_of_nonpos (Zmu n j') (by linarith)⟩
  set F':ℕ→ ℝ:=fun j'=>∑' i,g4 i* mw n (j'+ i+1)^(-A) with hF'
  have qp5:∀ j',HasSum (fun i=>g4 i* mw n (j'+ i+1)^(-A)) (F' j'):=fun j' =>
    (Zev (fun i=>(qcp _).1.le) (fun i=>(qcp _).2)).hasSum
  have qez : ∀ j', 0 ≤ F' j' ∧ F' j' ≤ 1 := fun j' =>
    ⟨tsum_nonneg fun i=>mul_nonneg (Zm3 i) (qcp _).1.le,
      by have:=hasSum_le (fun i=>mul_le_mul_of_nonneg_left (qcp (j'+ i+1)).2 (Zm3 i))
           (qp5 j') (Zoc.mul_right 1)
         linarith⟩
  set wf : ℕ → ℤ → ℝ := fun j' l' => if Zql n ε ξ j' l' then Real.exp (-ε ^ 3) else 1
    with hwf
  have qe7:∀ a b,0≤ wf a b∧ wf a b≤1:=fun a b=>by
    simp only [hwf]; split_ifs
    · exact ⟨(Real.exp_pos _).le,by linarith⟩
    · exact ⟨zero_le_one,le_rfl⟩
  set g:ℕ→ ℤ→ ℝ:=fun j' l'=>wf j' l'*(K* F' j') with hg
  have qa:∀ a b,0≤ g a b:=fun a b =>
    mul_nonneg (qe7 a b).1 (mul_nonneg qz (qez a).1)
  have qc : ∀ a b, g a b ≤ K := fun a b => by
    have h1:K* F' a≤ K:=by
      have:=mul_le_mul_of_nonneg_left (qez a).2 qz; linarith
    have h2:0≤ K* F' a:=mul_nonneg qz (qez a).1
    have:=mul_le_mul_of_nonneg_right (qe7 a b).2 h2
    simp only [hg]; linarith
  have qeb : Phi n ε ξ j l ≤ fpE g L j l := by
    refine Zk9 qb.le ξ hK1 qa qc L _ j l rfl (fun j' qp l' _=>?_)
    set f:ℕ→ ℝ:=fun j''=>K* mw n j''^(-A) with hf
    have qy:∀ i,0≤ f i:=fun i=>mul_nonneg qz (qcp i).1.le
    have hfB:∀ i,f i≤ K:=fun i=>by
      have:=mul_le_mul_of_nonneg_left (qcp i).2 qz; simp only [hf]; linarith
    have h1:=Zi5 qb.le ξ qy hfB j'
      (fun j'' qfd l''=>Zgn hK qr j'' (by omega) l'') l'
    have h2:∑' i,g4 i* f (j'+ i+1)= K* F' j':=by
      simp only [hf,hF']; rw [← tsum_mul_left]; congr 1; funext i; ring
    rw [h2] at h1
    have:Qf n ε ξ j' l'= wf j' l'* Phi n ε ξ j' l':=rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (qe7 j' l').1
  have hQ:Qf n ε ξ j l= Phi n ε ξ j l:=by
    have hW:¬ Zql n ε ξ j l:=fun h=>(Zjo.mp h).2.2 hB
    simp [Qf,hW]
  have qdm:mw n j= M:=by
    have:=Zrn qr 0; simp only [add_zero,Nat.cast_zero,sub_zero] at this
    rw [this]; apply max_eq_left; have:(0:ℝ)≤ m:=by positivity
    linarith
  rw [qdm,hQ]
  have hMA:0 < M^ A:=Real.rpow_pos_of_pos qq A
  set y:ℝ:=26/25 with hy
  have q6:(1:ℝ)≤ y:=by norm_num [y]
  set E:ℕ→ ℤ→ ℝ:=fun j' l'=>if Zql n ε ξ j' l' then (1:ℝ) else 0 with hE
  have hE0:∀ a b,0≤ E a b:=fun a b=>by simp only [hE]; split_ifs <;> norm_num
  have hE1:∀ a b,E a b≤1:=fun a b=>by simp only [hE]; split_ifs <;> norm_num
  set T:ℝ:=M^ A/ β with hT
  have hT0:0≤ T:=by positivity
  set Y:ℕ→ ℤ→ ℝ:=fun j' l'=>min (y^(l'- L)) T with hY
  have hY0:∀ a b,0≤ Y a b:=fun a b=>le_min (by positivity) hT0
  have hYT:∀ a b,Y a b≤ T:=fun a b=>min_le_right _ _
  have hEb:1/2≤ fpE E L j l:=Zlj hn hξ qb le_rfl qi hB
  have hYb:fpE Y L j l≤28 :=
    Zgy hY0 hYT (fun _ _ _=>min_le_left _ _) j l (by omega)
  have hα0:0≤ α:=(mul_pos (Real.exp_pos _) (Zqz h43)).le
  set c1:ℝ:=K* κ/ M^ A
  set c2:ℝ:=K* α/ M^ A
  set c3:ℝ:=K* β/ M^ A
  have q4:0≤ c1:=by positivity
  have hc2:0≤ c2:=by positivity
  have hc3:0≤ c3:=by positivity
  set BT:ℝ:=max T 1
  have hBT:1≤ BT:=le_max_right _ _
  have qhe:∀ a b,Y a b≤ BT:=fun a b=>(hYT a b).trans (le_max_left _ _)
  have qe6 : fpE (fun j' l' => g j' l' + c1 * E j' l') L j l ≤
      fpE (fun j' l'=>c2*1+ c3* Y j' l') L j l:=by
    refine Zhu (B:=K+ c1+1) (B':=c2+ c3* BT+1) (by linarith)
      (fun a b=>add_nonneg (qa a b) (mul_nonneg q4 (hE0 a b)))
      (fun a b=>by
        have:=mul_le_mul_of_nonneg_left (hE1 a b) q4; linarith only [this,qc a b])
      (by have:=mul_nonneg hc3 (le_trans zero_le_one hBT); linarith only [this,hc2])
      (fun a b=>add_nonneg (by positivity) (mul_nonneg hc3 (hY0 a b)))
      (fun a b=>by
        have:=mul_le_mul_of_nonneg_left (qhe a b) hc3; linarith only [this])
      L j l (fun j' l' hr=>?_)
    obtain ⟨hl',qp,qcn⟩:=hr
    obtain ⟨a,rfl⟩:∃ a:ℕ,j'= j+ a:=⟨j'- j,by omega⟩
    obtain ⟨o,ho⟩:∃ o:ℕ,l'= L+ o:=⟨(l'- L).toNat,by omega⟩
    have hao:2*(a:ℝ)+1≤ s+ o:=by
      have:2*(a:ℤ)+1≤ b0+ o:=by push_cast at qcn; omega
      simp only [qa1]; exact_mod_cast this
    have hRf : M ^ A * F' (j + a) =
        ∑' i:ℕ,g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A:=by
      simp only [hF']
      rw [← tsum_mul_left]; congr 1; funext i
      rw [show j + a + i + 1 = n / 2 - (m + 1) + (a + i + 1) by omega, Zrn qr,
        Real.div_rpow qq.le (by positivity),Real.rpow_neg (by positivity)]
      push_cast; ring
    obtain ⟨hsR,qn9⟩:=Zoj hA hM1 h43 hyM hao
    set Rf:=∑' i:ℕ,g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A with hRfdef
    have hR1 : 1 ≤ Rf := by
      have := hasSum_le (fun i => mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤
          (M / max (M - ((a + i + 1 : ℕ) : ℝ)) 1) ^ A from Real.one_le_rpow (by
            rw [le_div_iff₀ (by positivity)]; simp only [one_mul]
            exact max_le (by have:(0:ℝ)≤((a+ i+1:ℕ):ℝ):=by positivity
                             linarith) hM1) hA.le) (Zm3 i))
        (Zoc.mul_right 1) hsR.hasSum
      linarith
    have hRM : Rf ≤ M ^ A := by
      have := hasSum_le (fun i => mul_le_mul_of_nonneg_left (show
          (M / max (M - ((a + i + 1 : ℕ) : ℝ)) 1) ^ A ≤ M ^ A from Real.rpow_le_rpow
            (by positivity) (div_le_self qq.le (le_max_right _ _)) hA.le) (Zm3 i))
        hsR.hasSum (Zoc.mul_right (M^ A))
      linarith
    have hYo:Y (j+ a) l'= min (y^ o) T:=by
      simp only [hY]; rw [ho,show L+(o:ℤ)- L=(o:ℤ) by ring,zpow_natCast]
    have hRY:Rf≤ α+ β* Y (j+ a) l':=by
      rw [hYo]
      rcases le_total (y^ o) T with h | h
      · rw [min_eq_left h]; exact qn9
      · rw [min_eq_right h,hT,mul_div_cancel₀ _ hβ.ne']; linarith
    rw [← mul_le_mul_iff_of_pos_left hMA]
    have eL : M ^ A * (g (j + a) l' + c1 * E (j + a) l') =
        K*(wf (j+ a) l'* Rf+ κ* E (j+ a) l'):=by
      simp only [hg,c1]; rw [← hRf]; field_simp
    have eR:M^ A*(c2*1+ c3* Y (j+ a) l')= K*(α+ β* Y (j+ a) l'):=by
      simp only [c2,c3]; field_simp
    rw [eL,eR]
    apply mul_le_mul_of_nonneg_left _ qz
    refine le_trans ?_ hRY
    by_cases hw:Zql n ε ξ (j+ a) l'
    · have e1:wf (j+ a) l'= Real.exp (-ε^3):=by simp only [hwf]; rw [if_pos hw]
      have e2:E (j+ a) l'=1:=by simp only [hE]; rw [if_pos hw]
      rw [e1,e2,qid]
      have he1:Real.exp (-ε^3)≤1:=by linarith only [hκ,qid]
      have:=mul_le_mul_of_nonneg_left hR1 (sub_nonneg.mpr he1)
      linarith only [this]
    · have e1:wf (j+ a) l'=1:=by simp only [hwf]; rw [if_neg hw]
      have e2:E (j+ a) l'=0:=by simp only [hE]; rw [if_neg hw]
      rw [e1,e2]; linarith only
  rw [Zp9 hK1 qa qc (by linarith:(1:ℝ)≤ c1+1) (fun a b=>mul_nonneg q4 (hE0 a b))
      (fun a b=>by have:=mul_le_mul_of_nonneg_left (hE1 a b) q4; linarith),
    Zpd le_rfl hE0 hE1 q4,
    Zp9 (by linarith : (1 : ℝ) ≤ c2 + 1) (fun _ _ => by positivity)
      (fun _ _=>by linarith)
      (by have:=mul_nonneg hc3 (le_trans zero_le_one hBT); linarith:(1:ℝ)≤ c3* BT+1)
      (fun a b=>mul_nonneg hc3 (hY0 a b))
      (fun a b=>by have:=mul_le_mul_of_nonneg_left (qhe a b) hc3; linarith),
    Zpd le_rfl (fun _ _=>zero_le_one) (fun _ _=>le_rfl) hc2,
    Zpd hBT hY0 qhe hc3,Zpv] at qe6
  have h1:fpE g L j l≤ c2+ c3*28- c1*(1/2):=by
    have:=mul_le_mul_of_nonneg_left hEb q4
    have:=mul_le_mul_of_nonneg_left hYb hc3
    linarith only [this,qe6,mul_le_mul_of_nonneg_left hEb q4]
  have h2:M^ A*(c2+ c3*28- c1*(1/2))= K*(α+28* β- κ/2):=by
    simp only [c1,c2,c3]; field_simp
  have h3:K*(α+28* β- κ/2)≤ K*1 :=
    mul_le_mul_of_nonneg_left (by linarith only [qa4]) qz
  calc M^ A* Phi n ε ξ j l≤ M^ A* fpE g L j l:=mul_le_mul_of_nonneg_left qeb hMA.le
    _≤ M^ A*(c2+ c3*28- c1*(1/2)):=mul_le_mul_of_nonneg_left h1 hMA.le
    _= K*(α+28* β- κ/2):=h2
    _≤ K*1:=h3
    _= K:=mul_one K
lemma Zc5 {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100) :
  ε≤1/100:=by
 have:(1:ℝ)≤18^121:=one_le_pow₀ (by norm_num)
 nlinarith
theorem Zn {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (h5:Zdx) (h3:Zsj ε):TaoTheorem :=
 Zo qb (Zc5 qb qi) h5 (Zrt qb qi) h3
end TaoCollatz
end Tao_Sec7Case2

section Tao_Sec7Case3
open Finset Filter Topology
namespace TaoCollatz
lemma Zra:∀ (a:ℕ) {b:ℤ},b < 0→ cW a b=0
   | 0,b,hb=>by simp [cW,show b≠0 by omega]
   | a+1,b,hb=>by
     rw [Zqa]
     have:∀ c:ℕ,pW' c* cW a (b-((c+2:ℕ):ℤ))=0:=fun c=>by
      rw [Zra a (by omega),mul_zero]
     exact (tsum_congr this).trans tsum_zero
lemma Zjm {g g':ℕ→ ℤ→ ℝ} (j:ℕ) (l:ℤ) (h:∀ j' l',l < l'→ g j' l'= g' j' l') :
  Zr8 g j l= Zr8 g' j l:=by
 unfold Zr8 Zr4
 congr 1; funext a; congr 1; congr 1; funext b
 by_cases hb:b < 0
 · rw [Zra a hb]; ring
 · rw [h _ _ (by omega)]
lemma Zhk (c:ℝ) (g:ℕ→ ℤ→ ℝ) (j:ℕ) (l:ℤ) :
  Zr8 (fun j' l'=>c* g j' l') j l= c* Zr8 g j l:=by
 unfold Zr8 Zr4
 simp only [← tsum_mul_left]
 exact tsum_congr fun a=>tsum_congr fun b=>by ring
section bdd
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma Zhx (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
  (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (j:ℕ) (l:ℤ) :
  Zr8 (fun j' l'=>g j' l'+ g' j' l') j l= Zr8 g j l+ Zr8 g' j l:=by
 have h0:∀ j l,0≤ g j l+ g' j l:=fun j l=>add_nonneg (qa j l) (qe j l)
 have hB:∀ j l,g j l+ g' j l≤ B+ B':=fun j l=>add_le_add (qc j l) (qf j l)
 have hH:∀ a,Zr4 (fun j' l'=>g j' l'+ g' j' l') a j l= Zr4 g a j l+ Zr4 g' a j l:=by
  intro a
  unfold Zr4
  rw [← (Zic qa qc a j l).summable.tsum_add (Zic qe qf a j l).summable]
  congr 1; funext b; ring
 unfold Zr8
 simp_rw [hH,mul_add]
 exact (Zie qa qc j l).summable.tsum_add (Zie qe qf j l).summable
lemma Zlu (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
  (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l)
  (j:ℕ) (l:ℤ):Zr8 g j l≤ Zr8 g' j l:=by
 have hH:∀ a,Zr4 g a j l≤ Zr4 g' a j l:=fun a =>
  hasSum_le (fun b=>mul_le_mul_of_nonneg_left (qh _ _) (Zoi a b))
      (Zic qa qc a j l) (Zic qe qf a j l)
 exact hasSum_le (fun a=>mul_le_mul_of_nonneg_left (hH a) (Zm3 a))
  (Zie qa qc j l) (Zie qe qf j l)
end bdd
lemma Zp1 (g:ℕ→ ℤ→ ℝ) (L:ℤ) (j:ℕ) (l:ℤ) :
  fpE g L j l= Zr8 (fun j' l'=>if L < l' then g j' l' else fpE g L j' l') j l:=by
 rw [Zqx]
 apply Zjm
 intro j' l' h
 simp only [h,if_true]
lemma Zk4 (c:ℝ) (g:ℕ→ ℤ→ ℝ) (L:ℤ) :
   ∀ d:ℕ,∀ j l,(L- l).toNat= d→ fpE (fun j' l'=>c* g j' l') L j l= c* fpE g L j l:=by
 intro d
 induction d using Nat.strong_induction_on with
 | _ d ih =>
   intro j l hd
   rw [Zp1,Zp1,← Zhk]
   apply Zjm
   intro j' l' hl
   split_ifs with h1
   · rfl
   · exact ih _ (by omega) j' l' rfl
lemma Zmm (c:ℝ) (g:ℕ→ ℤ→ ℝ) (L:ℤ) (j:ℕ) (l:ℤ) :
 fpE (fun j' l'=>c* g j' l') L j l= c* fpE g L j l:=Zk4 c g L _ j l rfl
section bddfp
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma Zlv (hB:1≤ B) (qv:1≤ B') (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (L:ℤ) :
    ∀ d:ℕ,∀ j l,(L- l).toNat= d →
      fpE (fun j' l'=>g j' l'+ g' j' l') L j l= fpE g L j l+ fpE g' L j l:=by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j l hd
    have b1:∀ j' l',0≤(if L < l' then g j' l' else fpE g L j' l') ∧
        (if L < l' then g j' l' else fpE g L j' l')≤ B:=fun j' l'=>by
      split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact ⟨Zle hB qa qc _ _ _,Zrc hB qa qc _ _ _⟩
    have b2:∀ j' l',0≤(if L < l' then g' j' l' else fpE g' L j' l') ∧
        (if L < l' then g' j' l' else fpE g' L j' l')≤ B':=fun j' l'=>by
      split_ifs
      · exact ⟨qe _ _,qf _ _⟩
      · exact ⟨Zle qv qe qf _ _ _,Zrc qv qe qf _ _ _⟩
    rw [Zp1,Zp1 g,Zp1 g',
      ← Zhx (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
        (fun a b=>(b2 a b).2)]
    apply Zjm
    intro j' l' hl
    split_ifs with h1
    · rfl
    · exact ih _ (by omega) j' l' rfl
lemma Zov (hB:1≤ B) (qv:1≤ B') (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
  (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (L:ℤ) (j:ℕ) (l:ℤ) :
  fpE (fun j' l'=>g j' l'+ g' j' l') L j l= fpE g L j l+ fpE g' L j l :=
 Zlv hB qv qa qc qe qf L _ j l rfl
lemma Zpc (hB:1≤ B) (qv:1≤ B') (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l) (L:ℤ) :
    ∀ d:ℕ,∀ j l,(L- l).toNat= d→ fpE g L j l≤ fpE g' L j l:=by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j l hd
    rw [Zp1,Zp1 g']
    set h1:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else fpE g L j' l'
    set h2:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g' j' l' else fpE g' L j' l'
    set h1':ℕ→ ℤ→ ℝ:=fun j' l'=>if l < l' then h1 j' l' else 0
    set h2':ℕ→ ℤ→ ℝ:=fun j' l'=>if l < l' then h2 j' l' else 0
    have e1:Zr8 h1 j l= Zr8 h1' j l :=
      Zjm j l (fun j' l' hl=>by simp only [h1',hl,if_true])
    have e2:Zr8 h2 j l= Zr8 h2' j l :=
      Zjm j l (fun j' l' hl=>by simp only [h2',hl,if_true])
    have b1:∀ j' l',0≤ h1' j' l'∧ h1' j' l'≤ B:=fun j' l'=>by
      simp only [h1',h1]
      split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact ⟨Zle hB qa qc _ _ _,Zrc hB qa qc _ _ _⟩
      · exact ⟨le_rfl,by linarith⟩
    have b2:∀ j' l',0≤ h2' j' l'∧ h2' j' l'≤ B':=fun j' l'=>by
      simp only [h2',h2]
      split_ifs
      · exact ⟨qe _ _,qf _ _⟩
      · exact ⟨Zle qv qe qf _ _ _,Zrc qv qe qf _ _ _⟩
      · exact ⟨le_rfl,by linarith⟩
    rw [e1,e2]
    refine Zlu (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
      (fun a b=>(b2 a b).2) (fun j' l'=>?_) j l
    simp only [h1',h2',h1,h2]
    split_ifs with ha hb
    · exact qh _ _
    · exact ih _ (by omega) j' l' rfl
    · exact le_rfl
lemma Zn3 (hB:1≤ B) (qv:1≤ B') (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
  (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l) (L:ℤ)
  (j:ℕ) (l:ℤ):fpE g L j l≤ fpE g' L j l :=
 Zpc hB qv qa qc qe qf qh L _ j l rfl
end bddfp
open Classical in
noncomputable def wf (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 if Zql n ε ξ j l then Real.exp (-ε^3) else 1
lemma Zrl (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):0 < wf n ε ξ j l:=by
 unfold wf; split_ifs
 · exact Real.exp_pos _
 · exact one_pos
lemma Znb (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  wf n ε ξ j l≤1:=by
 unfold wf; split_ifs
 · rw [Real.exp_le_one_iff]; have:=pow_nonneg hε 3; linarith
 · exact le_rfl
lemma Zpg (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
 Qf n ε ξ j l= wf n ε ξ j l* Phi n ε ξ j l:=rfl
noncomputable def Zq7 (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) :
  ℕ→(ℕ→ ℤ→ ℝ)→ ℕ→ ℤ→ ℝ
 | 0,g=>g
 | p+1,g=>fun j l=>wf n ε ξ j l* Zr8 (Zq7 n ε ξ p g) j l
noncomputable def Zsf:ℕ→(ℕ→ ℤ→ ℝ)→ ℕ→ ℤ→ ℝ
 | 0,g=>g
 | p+1,g=>Zr8 (Zsf p g)
section ops
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma Zg6 (hε:0≤ ε) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) :
     ∀ p j l,0≤ Zq7 n ε ξ p g j l∧ Zq7 n ε ξ p g j l≤ B
   | 0,j,l=>⟨qa j l,qc j l⟩
   | p+1,j,l=>by
     have ih:∀ j l,0≤ Zq7 n ε ξ p g j l∧ Zq7 n ε ξ p g j l≤ B :=
      Zg6 hε qa qc p
     have h0:=Zis (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l
     have h1:=Zpa (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l
     have w0:=Zrl n ε ξ j l
     have w1:=Znb n hε ξ j l
     simp only [Zq7]
     refine ⟨mul_nonneg w0.le h0,?_⟩
     have hB:0≤ B:=h0.trans h1
     nlinarith
lemma Zig (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) :
     ∀ p j l,0≤ Zsf p g j l∧ Zsf p g j l≤ B
   | 0,j,l=>⟨qa j l,qc j l⟩
   | p+1,j,l=>by
     have ih:=Zig qa qc p
     exact ⟨Zis (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l,
      Zpa (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l⟩
lemma Zkv (c:ℝ) (g:ℕ→ ℤ→ ℝ) :
     ∀ p j l,Zq7 n ε ξ p (fun j' l'=>c* g j' l') j l= c* Zq7 n ε ξ p g j l
   | 0,j,l=>rfl
   | p+1,j,l=>by
     simp only [Zq7]
     have:Zq7 n ε ξ p (fun j' l'=>c* g j' l')= fun j' l'=>c* Zq7 n ε ξ p g j' l':=by
      funext j' l'; exact Zkv c g p j' l'
     rw [this,Zhk]; ring
lemma Zln (hε : 0 ≤ ε) (qa : ∀ j l, 0 ≤ g j l) (qc : ∀ j l, g j l ≤ B)
    (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') :
    ∀ p j l, Zq7 n ε ξ p (fun j' l' => g j' l' + g' j' l') j l =
      Zq7 n ε ξ p g j l+ Zq7 n ε ξ p g' j l
  | 0,j,l=>rfl
  | p + 1,j,l=>by
    simp only [Zq7]
    have : Zq7 n ε ξ p (fun j' l' => g j' l' + g' j' l') =
        fun j' l'=>Zq7 n ε ξ p g j' l'+ Zq7 n ε ξ p g' j' l':=by
      funext j' l'; exact Zln hε qa qc qe qf p j' l'
    have b1:=Zg6 (n:=n) (ξ:=ξ) hε qa qc p
    have b2:=Zg6 (n:=n) (ξ:=ξ) hε qe qf p
    rw [this, Zhx (fun a b => (b1 a b).1) (fun a b => (b1 a b).2) (fun a b => (b2 a b).1)
      (fun a b=>(b2 a b).2)]
    ring
lemma Zjd (hε:0≤ ε) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
     (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l) :
     ∀ p j l,Zq7 n ε ξ p g j l≤ Zq7 n ε ξ p g' j l
   | 0,j,l=>qh j l
   | p+1,j,l=>by
     simp only [Zq7]
     have b1:=Zg6 (n:=n) (ξ:=ξ) hε qa qc p
     have b2:=Zg6 (n:=n) (ξ:=ξ) hε qe qf p
     exact mul_le_mul_of_nonneg_left (Zlu (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)
      (fun a b=>Zjd hε qa qc qe qf qh p a b) j l) (Zrl n ε ξ j l).le
lemma Zeu (hε:0≤ ε) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) :
     ∀ p j l,Zq7 n ε ξ p g j l≤ Zsf p g j l
   | 0,j,l=>le_rfl
   | p+1,j,l=>by
     simp only [Zq7,Zsf]
     have b1:=Zg6 (n:=n) (ξ:=ξ) hε qa qc p
     have b2:=Zig qa qc p
     have h:=Zlu (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)
      (fun a b=>Zeu hε qa qc p a b) j l
     have h0:=Zis (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) j l
     have w1:=Znb n hε ξ j l
     have w0:=Zrl n ε ξ j l
     nlinarith
end ops
lemma Ziy {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {g:ℕ→ ℤ→ ℝ} {B:ℝ}
     (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (j₀:ℕ)
     (hQ:∀ j',j₀ < j'→∀ l',Qf n ε ξ j' l'≤ g j' l') :
     ∀ p j',j₀ < j'→∀ l',Qf n ε ξ j' l'≤ Zq7 n ε ξ p g j' l'
   | 0,j',qp,l'=>hQ j' qp l'
   | p+1,j',qp,l'=>by
     have b:=Zg6 (n:=n) (ξ:=ξ) hε qa qc p
     rw [Zpg]
     simp only [Zq7]
     refine mul_le_mul_of_nonneg_left ?_ (Zrl n ε ξ j' l').le
     exact Zij hε ξ (fun a b'=>(b a b').1) (fun a b'=>(b a b').2) j'
      (fun j'' qfd l''=>Ziy hε ξ qa qc j₀ hQ p j'' (by omega) l'') l'
theorem Zcf {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {g:ℕ→ ℤ→ ℝ}
  {B:ℝ} (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (P:ℕ) (L:ℤ)
  (j:ℕ) (l:ℤ) (hQ:∀ j',j < j'→∀ l',Qf n ε ξ j' l'≤ g j' l') :
  Phi n ε ξ j l≤ fpE (Zq7 n ε ξ P g) L j l:=by
 have b:=Zg6 (n:=n) (ξ:=ξ) hε qa qc P
 exact Zk9 hε ξ hB (fun a b'=>(b a b').1) (fun a b'=>(b a b').2) L _ j l rfl
  (fun j' qp l' _=>Ziy hε ξ qa qc j hQ P j' qp l')
def Zni (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (m:ℕ) (l:ℤ):Prop :=
   1≤ n/2-(m+1)∧ Blk n ε ξ (n/2-(m+1)) l ∧
    ((m:ℝ)+1)/ Real.log ((m:ℝ)+1)^2 < (Zsa n ε ξ (n/2-(m+1)) l:ℝ)
noncomputable def Zsy (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℤ :=
 (Znq n ε ξ (j,l)).2
def Znn (ε:ℝ):Prop :=
  ∀ A : ℝ,0 < A→∃ P C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m : ℕ, C₀ ≤ m → m + 1 ≤ n / 2 → ∀ l : ℤ, Zni n ε ξ m l →
      fpE (Zq7 n ε ξ P (fun j' _ => mw n j' ^ (-A))) (Zsy n ε ξ (n / 2 - (m + 1)) l)
        (n/2-(m+1)) l≤((m:ℝ)+1)^(-A)
lemma Zb4 (n:ℕ) {A:ℝ} (hA:0≤ A) (j:ℕ) :
  0≤ mw n j^(-A)∧ mw n j^(-A)≤1 :=
 ⟨(Real.rpow_pos_of_pos (Zqw n j) _).le,
  Real.rpow_le_one_of_one_le_of_nonpos (Zmu n j) (by linarith)⟩
theorem Zgp {ε:ℝ} (hε:0 < ε) (h:Znn ε):Zsj ε:=by
  intro A hA
  obtain ⟨P,C₀,hW⟩:=h A hA
  refine ⟨C₀,fun n hn ξ hξ m hm qr K hK l hj ⟨hB,hs⟩=>?_⟩
  set j:=n/2-(m+1) with qe3
  have hK1:=Zc8 hK
  have hb:=Zb4 n hA.le
  set g:ℕ→ ℤ→ ℝ:=fun j' _=>K* mw n j'^(-A) with hg
  have qa:∀ j' l',0≤ g j' l':=fun j' _=>mul_nonneg (by linarith) (hb j').1
  have qc:∀ j' l',g j' l'≤ K:=fun j' _=>by
   have:=(hb j').2; simp only [hg]; nlinarith
  have qeb:=Zcf hε.le ξ hK1 qa qc P (Zsy n ε ξ j l) j l
   (fun j' qp l'=>Zgn hK qr j' qp l')
  have hsm:Zq7 n ε ξ P g= fun j' l'=>K* Zq7 n ε ξ P (fun j' _=>mw n j'^(-A)) j' l':=by
   funext j' l'; exact Zkv K _ P j' l'
  rw [hsm,Zmm] at qeb
  have hW':=hW n hn ξ hξ m hm qr l ⟨hj,hB,hs⟩
  have hnW:¬ Zql n ε ξ j l:=fun hw=>(Zjo.mp hw).2.2 hB
  have hQ:Qf n ε ξ j l= Phi n ε ξ j l:=by simp [Qf,hnW]
  have qdm:mw n j=(m:ℝ)+1:=by
   have:=Zrn qr 0; simp only [add_zero,Nat.cast_zero,sub_zero] at this
   rw [this]; apply max_eq_left; have:(0:ℝ)≤ m:=by positivity
   linarith
  have hM:0 < (m:ℝ)+1:=by positivity
  rw [hQ,qdm]
  have hMA:((m:ℝ)+1)^ A*((m:ℝ)+1)^(-A)=1:=by
   rw [← Real.rpow_add hM]; simp
  have qd:0≤((m:ℝ)+1)^ A:=(Real.rpow_pos_of_pos hM A).le
  calc ((m:ℝ)+1)^ A* Phi n ε ξ j l
      ≤ ((m:ℝ)+1)^ A*(K*((m:ℝ)+1)^(-A)):=by
        apply mul_le_mul_of_nonneg_left _ qd
        exact qeb.trans (mul_le_mul_of_nonneg_left hW' (by linarith))
   _= K:=by rw [mul_left_comm,hMA,mul_one]
open Classical in
noncomputable def Zqs (j:ℕ) (M:ℝ) (j':ℕ):ℝ:=if (j:ℝ)+9/10* M≤ j' then 1 else 0
def Zml (ε:ℝ):Prop :=
  ∀ A : ℝ,0 < A→∃ P C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m : ℕ, C₀ ≤ m → m + 1 ≤ n / 2 → ∀ l : ℤ, Zni n ε ξ m l →
      fpE (Zq7 n ε ξ P (fun _ _ => 1)) (Zsy n ε ξ (n / 2 - (m + 1)) l) (n / 2 - (m + 1)) l
        ≤ (10:ℝ)^(-A-1)
def Zo9 (ε:ℝ):Prop :=
  ∀ A : ℝ,0 < A→∀ P:ℕ,∃ C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m : ℕ, C₀ ≤ m → m + 1 ≤ n / 2 → ∀ l : ℤ, Zni n ε ξ m l →
      fpE (Zsf P (fun j' _ => Zqs (n / 2 - (m + 1)) ((m : ℝ) + 1) j'))
        (Zsy n ε ξ (n/2-(m+1)) l) (n/2-(m+1)) l≤((m:ℝ)+1)^(-A)/2
lemma Zg0 (j:ℕ) (M:ℝ) (j':ℕ):0≤ Zqs j M j'∧ Zqs j M j'≤1:=by
 unfold Zqs; split_ifs <;> norm_num
lemma Zpp {n m:ℕ} (qr:m+1≤ n/2) {A:ℝ} (hA:0 < A) (j':ℕ) :
   mw n j'^(-A)≤((m:ℝ)+1)^(-A)*(10^ A +
      ((m:ℝ)+1)^ A* Zqs (n/2-(m+1)) ((m:ℝ)+1) j'):=by
 set M:ℝ:=(m:ℝ)+1 with qa0
 have hM:0 < M:=by positivity
 have hMA:M^(-A)* M^ A=1:=by rw [← Real.rpow_add hM]; simp
 have hjr:((n/2-(m+1):ℕ):ℝ)=((n/2:ℕ):ℝ)- M:=by
   rw [Nat.cast_sub qr]; push_cast; ring
 have h10:(0:ℝ)≤10^ A:=by positivity
 have hMn:0≤ M^(-A):=by positivity
 unfold Zqs
 split_ifs with hf
 · rw [mul_one,mul_add,hMA]
   have:=(Zb4 n hA.le j').2
   nlinarith
 · push Not at hf
   rw [hjr] at hf
   rw [mul_zero,add_zero]
   have qe9:M/10≤ mw n j':=by
      unfold mw; refine le_trans ?_ (le_max_left _ _); linarith
   have h1:mw n j'^(-A)≤(M/10)^(-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) qe9 (by linarith)
   have h2:(M/10)^(-A)= M^(-A)*10^ A:=by
      rw [Real.div_rpow hM.le (by norm_num),Real.rpow_neg (by norm_num:(0:ℝ)≤10),
       div_inv_eq_mul]
   linarith
theorem Zit {ε:ℝ} (hε:0 < ε) (hW:Zml ε) (hT:Zo9 ε) :
     Znn ε:=by
  intro A hA
  obtain ⟨P,C₁,hW⟩:=hW A hA
  obtain ⟨C₂,hT⟩:=hT A hA P
  refine ⟨P,max C₁ C₂,fun n hn ξ hξ m hm qr l hD=>?_⟩
  set j:=n/2-(m+1) with qe3
  set M:ℝ:=(m:ℝ)+1 with qa0
  have hM:0 < M:=by positivity
  set L:=Zsy n ε ξ j l
  have hb:=Zb4 n hA.le
  have hW':=hW n hn ξ hξ m (le_of_max_le_left hm) qr l hD
  have hT':=hT n hn ξ hξ m (le_of_max_le_right hm) qr l hD
  set f:ℕ→ ℤ→ ℝ:=fun j' _=>Zqs j M j' with hf
  have qy:∀ j' l',0≤ f j' l':=fun j' _=>(Zg0 j M j').1
  have hf1:∀ j' l',f j' l'≤1:=fun j' _=>(Zg0 j M j').2
  set a:ℝ:=M^(-A)*10^ A with ha
  set c:ℝ:=M^(-A)* M^ A with hc
  have hMA:c=1:=by rw [hc,← Real.rpow_add hM]; simp
  have ha0:0≤ a:=by positivity
  set G:ℕ→ ℤ→ ℝ:=fun j' l'=>a*1+ c* f j' l' with hG
  have hG0:∀ j' l',0≤ G j' l':=fun j' l'=>by
     simp only [hG,hMA]; have:=qy j' l'; positivity
  have hGB:∀ j' l',G j' l'≤ a+1:=fun j' l'=>by
     simp only [hG,hMA]; have:=hf1 j' l'; linarith
  have qh:∀ j' (l':ℤ),mw n j'^(-A)≤ G j' l':=fun j' l'=>by
     have:=Zpp qr hA j'
     simp only [hG,hc,ha]; rw [← qa0] at this; nlinarith
  have qg1:∀ j' l',Zq7 n ε ξ P (fun j' _=>mw n j'^(-A)) j' l' ≤
      Zq7 n ε ξ P G j' l' :=
     Zjd hε.le (fun j' _=>(hb j').1) (fun j' _=>(hb j').2) hG0 hGB qh P
  have qac:∀ j' l',Zq7 n ε ξ P G j' l' =
      a* Zq7 n ε ξ P (fun _ _=>1) j' l'+ c* Zq7 n ε ξ P f j' l':=by
     intro j' l'
     rw [Zln hε.le (g:=fun _ _=>a*1) (B:=a) (fun _ _=>by positivity)
      (fun _ _=>le_of_eq (mul_one a)) (fun j' l'=>mul_nonneg (by rw [hMA]; norm_num) (qy j' l'))
      (fun j' l'=>by rw [hMA,one_mul]; exact hf1 j' l'),
      Zkv a (fun _ _=>1),Zkv c f]
  have b1:=Zg6 (n:=n) (ξ:=ξ) hε.le (g:=fun _ _=>(1:ℝ))
     (fun _ _=>zero_le_one) (fun _ _=>le_rfl) P
  have b2:=Zg6 (n:=n) (ξ:=ξ) hε.le qy hf1 P
  have bS:=Zg6 (n:=n) (ξ:=ξ) hε.le (fun j' _=>(hb j').1)
     (fun j' _=>(hb j').2) P
  have bG:=Zg6 (n:=n) (ξ:=ξ) hε.le hG0 hGB P
  have h1:fpE (Zq7 n ε ξ P (fun j' _=>mw n j'^(-A))) L j l ≤
      fpE (Zq7 n ε ξ P G) L j l :=
     Zn3 le_rfl (by linarith) (fun a b=>(bS a b).1) (fun a b=>(bS a b).2)
      (fun a b=>(bG a b).1) (fun a b=>(bG a b).2) qg1 L j l
  have qoa:Zq7 n ε ξ P G= fun j' l' =>
      a* Zq7 n ε ξ P (fun _ _=>1) j' l'+ c* Zq7 n ε ξ P f j' l':=by
     funext j' l'; exact qac j' l'
  have h2:fpE (Zq7 n ε ξ P G) L j l =
      a* fpE (Zq7 n ε ξ P (fun _ _=>1)) L j l+ c* fpE (Zq7 n ε ξ P f) L j l:=by
     rw [qoa,Zov (B:=a+1) (B':=1) (by linarith) le_rfl
      (fun j' l'=>mul_nonneg ha0 (b1 j' l').1)
      (fun j' l'=>by have:=(b1 j' l').2; nlinarith)
      (fun j' l'=>mul_nonneg (by rw [hMA]; norm_num) (b2 j' l').1)
      (fun j' l'=>by rw [hMA,one_mul]; exact (b2 j' l').2),
      Zmm,Zmm]
  have h3:fpE (Zq7 n ε ξ P f) L j l≤ fpE (Zsf P f) L j l:=by
     have bi:=Zig qy hf1 P
     exact Zn3 le_rfl le_rfl (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)
      (fun a b=>(bi a b).1) (fun a b=>(bi a b).2)
      (fun a b=>Zeu hε.le qy hf1 P a b) L j l
  have h10:a*(10:ℝ)^(-A-1)= M^(-A)/10:=by
     have e:(10:ℝ)^ A*10^(-A-1)=1/10:=by
      rw [← Real.rpow_add (by norm_num),show A+(-A-1) = -1 by ring,Real.rpow_neg_one]
      norm_num
     rw [ha,mul_assoc,e]; ring
  calc fpE (Zq7 n ε ξ P (fun j' _=>mw n j'^(-A))) L j l
      ≤ a* fpE (Zq7 n ε ξ P (fun _ _=>1)) L j l+ c* fpE (Zq7 n ε ξ P f) L j l:=by
        rw [← h2]; exact h1
     _≤ a*(10:ℝ)^(-A-1)+1*(M^(-A)/2):=by
        rw [hMA]
        gcongr
        exact h3.trans hT'
     _≤ M^(-A):=by
        rw [h10]; have:0≤ M^(-A):=by positivity
        linarith
theorem Zc {ε:ℝ} (hε:0 < ε) (hW:Zml ε) (hT:Zo9 ε) :
  Zsj ε :=
 Zgp hε (Zit hε hW hT)
end TaoCollatz
end Tao_Sec7Case3

section Tao_Sec7Lemma79
open Finset Filter Topology
namespace TaoCollatz
noncomputable def Zse:ℕ→(List (ℕ× ℤ)→ ℝ)→ ℕ→ ℤ→ ℝ
 | 0,F,_,_=>F []
 | T+1,F,j,l=>Zr8 (fun j' l'=>Zse T (fun ps=>F ((j',l') :: ps)) j' l') j l
lemma Zhj {B:ℝ}:∀ (T:ℕ) (F:List (ℕ× ℤ)→ ℝ),(∀ ps,0≤ F ps∧ F ps≤ B) →
     ∀ j l,0≤ Zse T F j l∧ Zse T F j l≤ B
   | 0,F,hF,_,_=>hF []
   | T+1,F,hF,j,l=>by
     have ih:∀ j' l',0≤ Zse T (fun ps=>F ((j',l') :: ps)) j' l' ∧
       Zse T (fun ps=>F ((j',l') :: ps)) j' l'≤ B :=
      fun j' l'=>Zhj T _ (fun ps=>hF _) j' l'
     simp only [Zse]
     exact ⟨Zis (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l,
      Zpa (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l⟩
lemma Zly (c:ℝ):∀ (T:ℕ) (F:List (ℕ× ℤ)→ ℝ) j l,
   Zse T (fun ps=>c* F ps) j l= c* Zse T F j l
 | 0,F,_,_=>rfl
 | T+1,F,j,l=>by
   simp only [Zse]
   rw [← Zhk]
   congr 1; funext j' l'
   exact Zly c T _ j' l'
lemma Zju (c:ℝ):∀ (T:ℕ) j l,Zse T (fun _=>c) j l= c
   | 0,_,_=>rfl
   | T+1,j,l=>by
     simp only [Zse]
     have:(fun j' l'=>Zse T (fun _=>c) j' l')= fun _ _=>c*1:=by
      funext j' l'; rw [Zju c T,mul_one]
     rw [this,Zhk,Zkw,mul_one]
open Classical in
noncomputable def Zpf (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 if Zql n ε ξ j l then 1 else 0
lemma Zef (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  0≤ Zpf n ε ξ j l∧ Zpf n ε ξ j l≤1:=by
 unfold Zpf; split_ifs <;> norm_num
open Classical in
noncomputable def zF (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):ℤ→ ℕ→ List (ℕ× ℤ)→ ℝ
 | _,0,_=>1
 | _,_+1,[]=>0
 | lam,R+1,y :: ps =>
   if Blk n ε ξ y.1 y.2∧ lam < y.2 then Real.exp ε* zF n ε ξ (Zsy n ε ξ y.1 y.2) R ps
   else (if Zql n ε ξ y.1 y.2 then Real.exp (-1) else 1)* zF n ε ξ lam (R+1) ps
noncomputable def Zqv (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) (R:ℕ) :
  List (ℕ× ℤ)→ ℝ :=
 open Classical in
 if Blk n ε ξ j l∧1≤ R then fun ps=>Real.exp ε* zF n ε ξ (Zsy n ε ξ j l) (R-1) ps
 else zF n ε ξ l R
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
lemma Znu (hε:0≤ ε):∀ (lam:ℤ) (R:ℕ) (ps:List (ℕ× ℤ)),
    0≤ zF n ε ξ lam R ps∧ zF n ε ξ lam R ps≤ Real.exp (ε* R)
  | _,0,_=>by simp [zF]
  | _,_+1,[]=>by simp only [zF]; exact ⟨le_rfl,(Real.exp_pos _).le⟩
  | lam,R+1,y :: ps=>by
    simp only [zF]
    split_ifs with h1 h2
    · obtain ⟨a,b⟩:=Znu hε (Zsy n ε ξ y.1 y.2) R ps
      refine ⟨mul_nonneg (Real.exp_pos _).le a,?_⟩
      calc Real.exp ε* zF n ε ξ (Zsy n ε ξ y.1 y.2) R ps≤ Real.exp ε* Real.exp (ε* R) :=
            mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
       _= Real.exp (ε*((R+1:ℕ):ℝ)):=by rw [← Real.exp_add]; push_cast; ring_nf
    · obtain ⟨a,b⟩:=Znu hε lam (R+1) ps
      refine ⟨mul_nonneg (Real.exp_pos _).le a,?_⟩
      have:Real.exp (-1)≤1:=by rw [Real.exp_le_one_iff]; norm_num
      nlinarith [Real.exp_pos (-1)]
    · obtain ⟨a,b⟩:=Znu hε lam (R+1) ps
      simpa using And.intro a b
def Zm6 (ε c₀:ℝ):Prop :=
  ∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val)→∀ (j:ℕ) (l:ℤ),Blk n ε ξ j l →
    c₀≤ fpE (Zpf n ε ξ) (Zsy n ε ξ j l) j l
lemma Zdn (lam:ℤ) (j:ℕ) (l:ℤ) :
  0≤ fpE (Zpf n ε ξ) lam j l∧ fpE (Zpf n ε ξ) lam j l≤1 :=
 ⟨Zle le_rfl (fun a b=>(Zef n ε ξ a b).1)
      (fun a b=>(Zef n ε ξ a b).2) lam j l,
  Zrc le_rfl (fun a b=>(Zef n ε ξ a b).1)
      (fun a b=>(Zef n ε ξ a b).2) lam j l⟩
lemma Zik:0≤1- Real.exp (-1)∧1- Real.exp (-1)≤1:=by
 have h1:Real.exp (-1)≤1:=by rw [Real.exp_le_one_iff]; norm_num
 have h0:=Real.exp_pos (-1)
 constructor <;> linarith
open Classical in
theorem Zlo (hε : 0 ≤ ε) (hn : 1 ≤ n) (hξ : ¬ 3 ∣ ξ.val) {c₀ : ℝ}
    (hW:Zm6 ε c₀) (hεc:Real.exp ε*(1-(1- Real.exp (-1))* c₀)≤1) :
    ∀ (T : ℕ) (lam : ℤ) (R : ℕ) (j : ℕ) (l : ℤ), 1 ≤ R →
      Zse T (zF n ε ξ lam R) j l ≤
        Real.exp ε*(1-(1- Real.exp (-1))* fpE (Zpf n ε ξ) lam j l):=by
  obtain ⟨κ0,κ1⟩:=Zik
  set κ:=1- Real.exp (-1) with hκ
  have he:=Real.exp_pos ε
  intro T
  induction T with
  | zero =>
    intro lam R j l hR
    obtain ⟨R',rfl⟩:∃ R',R= R'+1:=⟨R-1,by omega⟩
    simp only [Zse,zF]
    have:=(Zdn (n:=n) (ε:=ε) (ξ:=ξ) lam j l).2
    have:0≤1- κ* fpE (Zpf n ε ξ) lam j l:=by nlinarith
    positivity
  | succ T ih =>
    intro lam R j l hR
    obtain ⟨R',rfl⟩:∃ R',R= R'+1:=⟨R-1,by omega⟩
    simp only [Zse]
    set V : ℕ → ℤ → ℝ := fun j' l' =>
      Zse T (fun ps=>zF n ε ξ lam (R'+1) ((j',l') :: ps)) j' l' with hV
    set h : ℕ → ℤ → ℝ := fun j' l' =>
      if lam < l' then Zpf n ε ξ j' l' else fpE (Zpf n ε ξ) lam j' l' with hh
    have hb:∀ j' l',0≤ h j' l'∧ h j' l'≤1:=fun j' l'=>by
      simp only [hh]; split_ifs
      · exact Zef n ε ξ j' l'
      · exact Zdn lam j' l'
    have hVb:∀ j' l',0≤ V j' l'∧ V j' l'≤ Real.exp (ε*((R'+1:ℕ):ℝ)) :=
      fun j' l'=>Zhj T _ (fun ps=>Znu hε _ _ _) j' l'
    have key : ∀ j' l', V j' l' ≤ Real.exp ε * (1 - κ * h j' l') := by
      intro j' l'
      have eV : V j' l' = Zse T (fun ps =>
          if Blk n ε ξ j' l' ∧ lam < l' then
            Real.exp ε* zF n ε ξ (Zsy n ε ξ j' l') R' ps
          else (if Zql n ε ξ j' l' then Real.exp (-1) else 1) *
            zF n ε ξ lam (R'+1) ps) j' l':=by
        simp only [hV,zF]
      rw [eV]
      by_cases hc:Blk n ε ξ j' l'∧ lam < l'
      · simp only [hc, and_self, if_true]
        rw [Zly]
        have hnw:¬ Zql n ε ξ j' l':=fun hw=>(Zjo.mp hw).2.2 hc.1
        have hh0:h j' l'=0:=by simp [hh,hc.2,Zpf,hnw]
        rw [hh0,mul_zero,sub_zero,mul_one]
        rcases Nat.eq_zero_or_pos R' with hR0 | hR0
        · subst hR0
          have:zF n ε ξ (Zsy n ε ξ j' l') 0= fun _=>1:=by
            funext ps; simp [zF]
          rw [this,Zju,mul_one]
        · have h1:=ih (Zsy n ε ξ j' l') R' j' l' hR0
          have h2:=hW n hn ξ hξ j' l' hc.1
          have h3:Real.exp ε*(1- κ* fpE (Zpf n ε ξ) (Zsy n ε ξ j' l') j' l')≤1 :=
            le_trans (mul_le_mul_of_nonneg_left (by nlinarith) he.le) hεc
          have h4:=(Zhj T _ (fun ps=>Znu (n:=n) (ξ:=ξ) hε
            (Zsy n ε ξ j' l') R' ps) j' l').1
          nlinarith
      · simp only [hc, if_false]
        rw [Zly]
        have h1:=ih lam (R'+1) j' l' (by omega)
        have hψ:=Zdn (n:=n) (ε:=ε) (ξ:=ξ) lam j' l'
        have hκψ:=mul_nonneg κ0 hψ.1
        have hκψ':κ* fpE (Zpf n ε ξ) lam j' l'≤1:=by nlinarith
        have qd:0≤1- κ* fpE (Zpf n ε ξ) lam j' l':=by nlinarith
        have hw0:0≤ Zse T (zF n ε ξ lam (R'+1)) j' l' :=
          (Zhj T _ (fun ps=>Znu (n:=n) (ξ:=ξ) hε lam (R'+1) ps) j' l').1
        have qhn:Real.exp (-1)≤1:=by rw [Real.exp_le_one_iff]; norm_num
        by_cases hl:lam < l'
        · have hnb:¬ Blk n ε ξ j' l':=fun hb'=>hc ⟨hb',hl⟩
          by_cases hwt:Zql n ε ξ j' l'
          · have hh1:h j' l'=1:=by simp [hh,hl,Zpf,hwt]
            simp only [hwt,if_true,hh1,mul_one]
            have:1- κ= Real.exp (-1):=by rw [hκ]; ring
            rw [this]
            have h5:Zse T (zF n ε ξ lam (R'+1)) j' l'≤ Real.exp ε:=by nlinarith
            have:=Real.exp_pos (-1)
            nlinarith
          · have hh0:h j' l'=0:=by simp [hh,hl,Zpf,hwt]
            simp only [hwt,if_false,one_mul,hh0,mul_zero,sub_zero,mul_one]
            nlinarith
        · have hhψ:h j' l'= fpE (Zpf n ε ξ) lam j' l':=by simp [hh,hl]
          rw [hhψ]
          have qo9:(if Zql n ε ξ j' l' then Real.exp (-1) else 1)≤1:=by
            split_ifs <;> linarith
          have hw0':0≤(if Zql n ε ξ j' l' then Real.exp (-1) else 1):=by
            split_ifs
            · exact (Real.exp_pos _).le
            · norm_num
          calc (if Zql n ε ξ j' l' then Real.exp (-1) else 1) *
                Zse T (zF n ε ξ lam (R'+1)) j' l'
              ≤ 1 * Zse T (zF n ε ξ lam (R' + 1)) j' l' :=
                mul_le_mul_of_nonneg_right qo9 hw0
            _≤ _:=by rw [one_mul]; exact h1
    have hfp:fpE (Zpf n ε ξ) lam j l= Zr8 h j l:=by
      rw [Zp1]
    have qg : Zr8 V j l + Real.exp ε * κ * Zr8 h j l ≤ Real.exp ε := by
      have hc:0≤ Real.exp ε* κ:=mul_nonneg he.le κ0
      rw [← Zhk]
      rw [← Zhx (fun a b => (hVb a b).1) (fun a b => (hVb a b).2)
        (g':=fun a b=>Real.exp ε* κ* h a b) (B':=Real.exp ε* κ)
        (fun a b=>mul_nonneg hc (hb a b).1)
        (fun a b=>by have:=(hb a b).2; nlinarith)]
      have:=Zpa (g:=fun a b=>V a b+ Real.exp ε* κ* h a b) (B:=Real.exp ε)
        (fun a b=>add_nonneg (hVb a b).1 (mul_nonneg hc (hb a b).1))
        (fun a b=>by have:=key a b; nlinarith) j l
      exact this
    rw [hfp]
    nlinarith
theorem Zqn (hε:0≤ ε) (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {c₀:ℝ}
   (hW:Zm6 ε c₀) (hεc:Real.exp ε*(1-(1- Real.exp (-1))* c₀)≤1)
   (T R:ℕ) (j:ℕ) (l:ℤ):Zse T (Zqv n ε ξ j l R) j l≤ Real.exp ε:=by
 obtain ⟨κ0,κ1⟩:=Zik
 have he:=Real.exp_pos ε
 have one_le:(1:ℝ)≤ Real.exp ε:=by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hε
 unfold Zqv
 split_ifs with h
 · rw [Zly]
   rcases Nat.lt_or_ge R 2 with hR | hR
   · have:R-1=0:=by omega
     rw [this]
     have:zF n ε ξ (Zsy n ε ξ j l) 0= fun _=>1:=by funext ps; simp [zF]
     rw [this,Zju,mul_one]
   · have h1:=Zlo hε hn hξ hW hεc T (Zsy n ε ξ j l) (R-1) j l (by omega)
     have h2:=hW n hn ξ hξ j l h.1
     have h3:Real.exp ε*(1-(1- Real.exp (-1))* fpE (Zpf n ε ξ) (Zsy n ε ξ j l) j l)
         ≤ 1:=le_trans (mul_le_mul_of_nonneg_left (by nlinarith) he.le) hεc
     nlinarith
 · rcases Nat.eq_zero_or_pos R with hR | hR
   · subst hR
     have:zF n ε ξ l 0= fun _=>1:=by funext ps; simp [zF]
     rw [this,Zju]; exact one_le
   · have h1:=Zlo hε hn hξ hW hεc T l R j l hR
     have hψ:=Zdn (n:=n) (ε:=ε) (ξ:=ξ) l j l
     have:=mul_nonneg κ0 hψ.1
     nlinarith
end
end TaoCollatz
end Tao_Sec7Lemma79

section Tao_Sec7Case3Path
open Finset Filter Topology
namespace TaoCollatz
lemma Ziq {g g':ℕ→ ℤ→ ℝ} (j:ℕ) (l:ℤ)
  (h:∀ j' l',j < j'→ l+3≤ l'→ g j' l'= g' j' l'):Zr8 g j l= Zr8 g' j l:=by
 unfold Zr8 Zr4
 congr 1; funext a; congr 1; congr 1; funext b
 by_cases hb:b < 0
 · rw [Zra a hb]; ring
 · rw [h _ _ (by omega) (by omega)]
lemma Zgu {g g':ℕ→ ℤ→ ℝ} {B B':ℝ} (qa:∀ j l,0≤ g j l)
  (qc:∀ j l,g j l≤ B) (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (j:ℕ) (l:ℤ)
  (qh:∀ j' l',j < j'→ l+3≤ l'→ g j' l'≤ g' j' l'):Zr8 g j l≤ Zr8 g' j l:=by
 classical
 set G:ℕ→ ℤ→ ℝ:=fun j' l'=>if j < j'∧ l+3≤ l' then g j' l' else 0 with hG
 set G':ℕ→ ℤ→ ℝ:=fun j' l'=>if j < j'∧ l+3≤ l' then g' j' l' else 0 with hG'
 rw [Ziq j l (g':=G) (fun j' l' h1 h2=>by simp [hG,h1,h2]),
  Ziq j l (g:=g') (g':=G') (fun j' l' h1 h2=>by simp [hG',h1,h2])]
 have b1:∀ j' l',0≤ G j' l'∧ G j' l'≤ max B 0:=fun j' l'=>by
  simp only [hG]; split_ifs
  · exact ⟨qa _ _,(qc _ _).trans (le_max_left _ _)⟩
  · exact ⟨le_rfl,le_max_right _ _⟩
 have b2:∀ j' l',0≤ G' j' l'∧ G' j' l'≤ max B' 0:=fun j' l'=>by
  simp only [hG']; split_ifs
  · exact ⟨qe _ _,(qf _ _).trans (le_max_left _ _)⟩
  · exact ⟨le_rfl,le_max_right _ _⟩
 refine Zlu (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
  (fun a b=>(b2 a b).2) (fun j' l'=>?_) j l
 simp only [hG,hG']
 split_ifs with h
 · exact qh _ _ h.1 h.2
 · exact le_rfl
lemma Zjl {g g':ℕ→ ℤ→ ℝ} (L:ℤ) :
    ∀ d:ℕ,∀ j l,(L- l).toNat= d→(∀ j' l',j < j'→ g j' l'= g' j' l') →
      fpE g L j l= fpE g' L j l:=by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j l hd hgg
    rw [Zp1,Zp1 g']
    apply Ziq
    intro j' l' hj hl
    split_ifs with h1
    · exact hgg _ _ hj
    · exact ih _ (by omega) j' l' rfl (fun j'' l'' qfd=>hgg _ _ (by omega))
lemma Zh1 {g g':ℕ→ ℤ→ ℝ} (L:ℤ) (j:ℕ) (l:ℤ)
  (hgg:∀ j' l',j < j'→ g j' l'= g' j' l'):fpE g L j l= fpE g' L j l :=
 Zjl L _ j l rfl hgg
lemma Zn2 (c:ℝ) (L:ℤ) (j:ℕ) (l:ℤ):fpE (fun _ _=>c) L j l= c:=by
  have h1:∀ d:ℕ,∀ j l,(L- l).toNat= d→ fpE (fun _ _=>(1:ℝ)) L j l=1:=by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j l hd
      rw [Zp1]
      rw [Zjm j l (g':=fun _ _=>(1:ℝ)) (fun j' l' hl=>by
        split_ifs with h
        · rfl
        · exact ih _ (by omega) j' l' rfl)]
      exact Zkw j l
  have:=Zmm c (fun _ _=>(1:ℝ)) L j l
  simp only [mul_one] at this
  rw [this,h1 _ j l rfl,mul_one]
lemma Zp3 {ι:Type*} (s:Finset ι) (g:ι→ ℕ→ ℤ→ ℝ) (qa:∀ i j l,0≤ g i j l)
   (hg1:∀ i j l,g i j l≤1) (L:ℤ) (j:ℕ) (l:ℤ) :
   fpE (fun j' l'=>∑ i∈ s,g i j' l') L j l=∑ i∈ s,fpE (g i) L j l:=by
 classical
 induction s using Finset.induction_on with
 | empty =>
   simp only [Finset.sum_empty]; exact Zn2 0 L j l
 | insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   have qn:∀ j l,0≤∑ i∈ s,g i j l:=fun j l=>Finset.sum_nonneg fun i _=>qa i j l
   have hs1:∀ j l,∑ i∈ s,g i j l≤ s.card+1:=fun j l=>by
      have:∑ i∈ s,g i j l≤∑ i∈ s,(1:ℝ):=Finset.sum_le_sum fun i _=>hg1 i j l
      simp at this; linarith
   rw [Zov (B:=1) (B':=s.card+1) le_rfl (by linarith [s.card.cast_nonneg (α:=ℝ)])
      (qa a) (hg1 a) qn hs1,ih]
def Zs7:ℕ× ℤ→ List (ℕ× ℤ)→ ℕ→ ℕ× ℤ
 | y,_,0=>y
 | y,[],_+1=>y
 | _,z :: ps,p+1=>Zs7 z ps p
@[simp] lemma Znp (y:ℕ× ℤ) (ps:List (ℕ× ℤ)):Zs7 y ps 0= y:=by
 cases ps <;> rfl
@[simp] lemma ptAt_cons_succ (y z:ℕ× ℤ) (ps:List (ℕ× ℤ)) (p:ℕ) :
 Zs7 y (z :: ps) (p+1)= Zs7 z ps p:=rfl
def Zqu:ℕ× ℤ→ List (ℕ× ℤ)→ Prop
 | _,[]=>True
 | y,z :: ps=>y.1 < z.1∧ y.2+3≤ z.2∧ Zqu z ps
lemma Zms:∀ (ps:List (ℕ× ℤ)) (y:ℕ× ℤ) (p:ℕ),Zqu y ps→ p < ps.length →
   (Zs7 y ps p).1 < (Zs7 y ps (p+1)).1∧(Zs7 y ps p).2+3≤(Zs7 y ps (p+1)).2
 | [],_,_,_,h=>by simp at h
 | z :: ps,y,0,hv,_=>by simpa [Zqu] using And.intro hv.1 hv.2.1
 | z :: ps,y,p+1,hv,h=>by
   simp only [ptAt_cons_succ]
   exact Zms ps z p hv.2.2 (by simp at h; omega)
lemma Znk (ps : List (ℕ × ℤ)) (y : ℕ × ℤ) (hv : Zqu y ps) (p : ℕ) :
    ∀ q, p ≤ q → q ≤ ps.length →
      (Zs7 y ps p).1+(q- p)≤(Zs7 y ps q).1 ∧
       (Zs7 y ps p).2+3*((q- p:ℕ):ℤ)≤(Zs7 y ps q).2:=by
  intro q
  induction q with
  | zero => intro h _; obtain rfl:p=0:=by omega
            simp
  | succ q ih =>
    intro hpq hq
    rcases Nat.lt_or_ge q p with h | h
    · obtain rfl:p= q+1:=by omega
      simp
    · obtain ⟨h1,h2⟩:=ih h (by omega)
      obtain ⟨h3,h4⟩:=Zms ps y q hv (by omega)
      refine ⟨by omega,?_⟩
      have:((q+1- p:ℕ):ℤ)=((q- p:ℕ):ℤ)+1:=by omega
      rw [this]; linarith
lemma Zin:∀ (ps:List (ℕ× ℤ)) (y:ℕ× ℤ) (p:ℕ),p < ps.length →
   ps.drop p= Zs7 y ps (p+1) :: ps.drop (p+1)
 | [],_,_,h=>by simp at h
 | z :: ps,y,0,_=>by simp
 | z :: ps,y,p+1,h=>by
   simp only [List.drop_succ_cons,ptAt_cons_succ]
   exact Zin ps z p (by simp at h; omega)
section walk
lemma Zdl {B B':ℝ}:∀ (T:ℕ) (F G:List (ℕ× ℤ)→ ℝ)
     (_:∀ ps,0≤ F ps∧ F ps≤ B) (_:∀ ps,0≤ G ps∧ G ps≤ B') (y:ℕ× ℤ),
     (∀ ps,ps.length= T→ Zqu y ps→ F ps≤ G ps)→ Zse T F y.1 y.2≤ Zse T G y.1 y.2
   | 0,F,G,_,_,y,h=>h [] rfl trivial
   | T+1,F,G,hF,hG,y,h=>by
     simp only [Zse]
     have b1:=fun j' l'=>Zhj T (fun ps=>F ((j',l') :: ps)) (fun ps=>hF _) j' l'
     have b2:=fun j' l'=>Zhj T (fun ps=>G ((j',l') :: ps)) (fun ps=>hG _) j' l'
     refine Zgu (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2) y.1 y.2 (fun j' l' hj hl=>?_)
     exact Zdl T _ _ (fun ps=>hF _) (fun ps=>hG _) (j',l')
      (fun ps q2 hv=>h ((j',l') :: ps) (by simp [q2]) ⟨hj,hl,hv⟩)
lemma Zmr {B B':ℝ}:∀ (T:ℕ) (F G:List (ℕ× ℤ)→ ℝ)
     (_:∀ ps,0≤ F ps∧ F ps≤ B) (_:∀ ps,0≤ G ps∧ G ps≤ B') (j:ℕ) (l:ℤ),
     Zse T (fun ps=>F ps+ G ps) j l= Zse T F j l+ Zse T G j l
   | 0,F,G,_,_,_,_=>rfl
   | T+1,F,G,hF,hG,j,l=>by
     simp only [Zse]
     have b1:=fun j' l'=>Zhj T (fun ps=>F ((j',l') :: ps)) (fun ps=>hF _) j' l'
     have b2:=fun j' l'=>Zhj T (fun ps=>G ((j',l') :: ps)) (fun ps=>hG _) j' l'
     rw [← Zhx (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)]
     congr 1; funext j' l'
     exact Zmr T _ _ (fun ps=>hF _) (fun ps=>hG _) j' l'
lemma Znd {ι:Type*} (s:Finset ι) (T:ℕ) (F:ι→ List (ℕ× ℤ)→ ℝ)
   (hF:∀ i ps,0≤ F i ps∧ F i ps≤1) (j:ℕ) (l:ℤ) :
   Zse T (fun ps=>∑ i∈ s,F i ps) j l=∑ i∈ s,Zse T (F i) j l:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only [Finset.sum_empty]; exact Zju 0 T j l
 | insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   have hs:∀ ps,0≤∑ i∈ s,F i ps∧∑ i∈ s,F i ps≤ s.card:=fun ps=>by
      refine ⟨Finset.sum_nonneg fun i _=>(hF i ps).1,?_⟩
      have:∑ i∈ s,F i ps≤∑ i∈ s,(1:ℝ):=Finset.sum_le_sum fun i _=>(hF i ps).2
      simpa using this
   rw [Zmr T _ _ (hF a) hs,ih]
lemma Zfs (h:ℕ→ ℤ→ ℝ):∀ (T p:ℕ),p≤ T→∀ y:ℕ× ℤ,
     Zsf p h y.1 y.2= Zse T (fun ps=>h (Zs7 y ps p).1 (Zs7 y ps p).2) y.1 y.2
   | 0,p,hp,y=>by obtain rfl:p=0:=by omega
                  simp [Zsf,Zse]
   | T+1,0,_,y=>by
     simp only [Znp,Zsf]
     rw [Zju]
   | T+1,p+1,hp,y=>by
     simp only [Zsf,Zse,ptAt_cons_succ]
     congr 1; funext j' l'
     exact Zfs h T p (by omega) (j',l')
end walk
lemma Zba (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):∀ (T:ℕ) (y:ℕ× ℤ),
     Zq7 n ε ξ (T+1) (fun _ _=>1) y.1 y.2 =
      Zse T (fun ps=>((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod) y.1 y.2
   | 0,y=>by simp [Zq7,Zse,Zkw]
   | T+1,y=>by
     have ih:Zq7 n ε ξ (T+1) (fun _ _=>1)= fun j' l' =>
       Zse T (fun ps=>(((j',l') :: ps).map fun q=>wf n ε ξ q.1 q.2).prod) j' l':=by
      funext j' l'; exact Zba n ε ξ T (j',l')
     rw [show Zq7 n ε ξ (T+1+1) (fun _ _=>1) y.1 y.2 =
      wf n ε ξ y.1 y.2* Zr8 (Zq7 n ε ξ (T+1) (fun _ _=>1)) y.1 y.2 from rfl,ih]
     simp only [Zse,List.map_cons,List.prod_cons]
     rw [← Zhk]
     congr 1; funext j' l'
     rw [← Zly]
open Classical in
noncomputable def cnt (P:ℕ× ℤ→ Prop):List (ℕ× ℤ)→ ℕ
 | []=>0
 | z :: ps=>(if P z then 1 else 0)+ cnt P ps
open Classical in
lemma Zli (P:ℕ× ℤ→ Prop):∀ (ps:List (ℕ× ℤ)) (y:ℕ× ℤ),
    cnt P (y :: ps)=∑ p∈ range (ps.length+1),if P (Zs7 y ps p) then 1 else 0
  | [],y=>by
    rw [cnt,cnt,List.length_nil,zero_add,Finset.sum_range_one]; simp
  | z :: ps,y=>by
    rw [cnt,Zli P ps z,List.length_cons,
      Finset.sum_range_succ' (fun p=>if P (Zs7 y (z :: ps) p) then 1 else 0) (ps.length+1)]
    simp only [ptAt_cons_succ,Znp]
    rw [add_comm]
    congr 1
lemma Zkq (P:ℕ× ℤ→ Prop) (y:ℕ× ℤ) (ps:List (ℕ× ℤ)) :
  cnt P ps≤ cnt P (y :: ps):=by
 rw [cnt]; omega
open Classical in
lemma Zk8 (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):∀ ps:List (ℕ× ℤ),
   (ps.map fun q=>wf n ε ξ q.1 q.2).prod =
      Real.exp (-ε^3)^ cnt (fun q=>Zql n ε ξ q.1 q.2) ps
 | []=>by simp [cnt]
 | z :: ps=>by
   rw [List.map_cons,List.prod_cons,Zk8 n ε ξ ps,cnt,pow_add]
   unfold wf
   split_ifs <;> simp
lemma Zey (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (ps:List (ℕ× ℤ)) :
  0≤(ps.map fun q=>wf n ε ξ q.1 q.2).prod∧(ps.map fun q=>wf n ε ξ q.1 q.2).prod≤1:=by
 rw [Zk8]
 have h0:=Real.exp_pos (-ε^3)
 have h1:Real.exp (-ε^3)≤1:=by
  rw [Real.exp_le_one_iff]; have:=pow_nonneg hε 3; linarith
 exact ⟨pow_nonneg h0.le _,pow_le_one₀ h0.le h1⟩
end TaoCollatz
end Tao_Sec7Case3Path

section Tao_Sec7Case3White
open Finset Filter Topology
namespace TaoCollatz
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
open Classical in
noncomputable def Zqg (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):ℤ→ List (ℕ× ℤ)→ ℕ
 | _,[]=>0
 | lam,y :: ps =>
   if Blk n ε ξ y.1 y.2∧ lam < y.2 then Zqg n ε ξ (Zsy n ε ξ y.1 y.2) ps+1
   else Zqg n ε ξ lam ps
def Zqy (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):ℕ× ℤ→ Prop:=fun q=>Zql n ε ξ q.1 q.2
open Classical in
lemma Zrw : ∀ (ps : List (ℕ × ℤ)) (lam : ℤ) (R : ℕ), R ≤ Zqg n ε ξ lam ps →
    Real.exp (ε* R)* Real.exp (-(cnt (Zqy n ε ξ) ps:ℝ))≤ zF n ε ξ lam R ps
  | ps,lam,0,_=>by
    have:zF n ε ξ lam 0 ps=1:=by cases ps <;> rfl
    rw [this,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,Real.exp_le_one_iff]
    have:(0:ℝ)≤ cnt (Zqy n ε ξ) ps:=Nat.cast_nonneg _
    linarith
  | [],lam,R+1,h=>by simp [Zqg] at h
  | y :: ps, lam, R + 1, h => by
    simp only [zF,Zqg,cnt] at h ⊢
    by_cases hc:Blk n ε ξ y.1 y.2∧ lam < y.2
    · simp only [hc,and_self,if_true] at h ⊢
      have ih:=Zrw ps (Zsy n ε ξ y.1 y.2) R (by omega)
      have hnw:¬ Zqy n ε ξ y:=fun hw=>(Zjo.mp hw).2.2 hc.1
      simp only [hnw,if_false,zero_add]
      have e:Real.exp (ε*((R+1:ℕ):ℝ))= Real.exp ε* Real.exp (ε* R):=by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [e,mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
    · simp only [hc,if_false] at h ⊢
      have ih:=Zrw ps lam (R+1) h
      by_cases hw:Zqy n ε ξ y
      · have hw' : Zql n ε ξ y.1 y.2 := hw
        simp only [hw,hw',if_true]
        have e : Real.exp (-(((1 + cnt (Zqy n ε ξ) ps : ℕ)) : ℝ)) =
            Real.exp (-1)* Real.exp (-(cnt (Zqy n ε ξ) ps:ℝ)):=by
          rw [← Real.exp_add]; push_cast; ring_nf
        rw [e]
        calc Real.exp (ε*((R+1:ℕ):ℝ)) *
              (Real.exp (-1)* Real.exp (-(cnt (Zqy n ε ξ) ps:ℝ)))
            = Real.exp (-1)*(Real.exp (ε*((R+1:ℕ):ℝ)) *
                Real.exp (-(cnt (Zqy n ε ξ) ps:ℝ))):=by ring
          _≤ _:=mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      · have hw':¬ Zql n ε ξ y.1 y.2:=hw
        simp only [hw,hw',if_false,zero_add,one_mul]
        exact ih
lemma Zgj (hε:0≤ ε) (y:ℕ× ℤ) (R:ℕ) (ps:List (ℕ× ℤ)) :
    0≤ Zqv n ε ξ y.1 y.2 R ps∧ Zqv n ε ξ y.1 y.2 R ps≤ Real.exp (ε* R):=by
  unfold Zqv
  split_ifs with h
  · obtain ⟨a, b⟩ := Znu (n := n) (ξ := ξ) hε (Zsy n ε ξ y.1 y.2) (R - 1) ps
    refine ⟨mul_nonneg (Real.exp_pos _).le a,?_⟩
    calc Real.exp ε* zF n ε ξ (Zsy n ε ξ y.1 y.2) (R-1) ps
        ≤ Real.exp ε* Real.exp (ε*((R-1:ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
      _ = Real.exp (ε* R):=by
          rw [← Real.exp_add,Nat.cast_sub h.2]; push_cast; ring_nf
  · exact Znu hε _ _ _
lemma Zk0 (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
  {q:ℕ× ℤ} (hq:Blk n ε ξ q.1 q.2) :
  q.2≤ Zsy n ε ξ q.1 q.2∧((Zsy n ε ξ q.1 q.2:ℝ)- q.2)≤2* Zqo n ε ξ q:=by
 have h74:=Zp5 hn hξ qb (ρ:=1) le_rfl (by norm_num; linarith) q hq
 obtain ⟨qak,qn, -, -⟩:=h74
 have hq':(q.1,q.2)= q:=rfl
 unfold Zry tri at qak
 obtain ⟨h1,h2,h3⟩:=qak
 unfold Zsy
 rw [hq']
 refine ⟨h2,?_⟩
 have hl9:0 < Real.log 9:=Real.log_pos (by norm_num)
 have hl2:=Real.log_two_gt_d9
 have hj:(0:ℝ)≤(q.1:ℝ)-(Znq n ε ξ q).1:=by
  have:((Znq n ε ξ q).1:ℝ)≤ q.1:=by exact_mod_cast h1
  linarith
 have h2':(q.2:ℝ)≤(Znq n ε ξ q).2:=by exact_mod_cast h2
 have h4:(((Znq n ε ξ q).2:ℝ)- q.2)* Real.log 2≤ Zqo n ε ξ q:=by
  nlinarith
 nlinarith
def Zs2 (K W₀:ℕ):ℕ→ ℕ→ ℕ
 | i,0=>i
 | i,R+1=>Zs2 K W₀ (i+ K*4^ i+ W₀) R
lemma Zpq (K W₀:ℕ):∀ R i,i≤ Zs2 K W₀ i R
 | 0,_=>le_rfl
 | R+1,i=>le_trans (by omega) (Zpq K W₀ R (i+ K*4^ i+ W₀))
lemma Zm1 (K W₀:ℕ):∀ R i i',i≤ i'→ Zs2 K W₀ i R≤ Zs2 K W₀ i' R
   | 0,_,_,h=>h
   | R+1,i,i',h=>Zm1 K W₀ R _ _ (by
      have:4^ i≤4^ i':=Nat.pow_le_pow_right (by norm_num) h
      have:K*4^ i≤ K*4^ i':=Nat.mul_le_mul_left K this
      omega)
lemma Zi1 (K W₀:ℕ) (R i:ℕ):Zs2 K W₀ i R≤ Zs2 K W₀ i (R+1) :=
 Zm1 K W₀ R _ _ (by omega)
open Classical in
theorem Zma (hn : 1 ≤ n) (hξ : ¬ 3 ∣ ξ.val) (qb : 0 < ε) (hε : 18 * ε ≤ 1 / 100)
    {K W₀:ℕ} (hK:1≤ K) (y:ℕ× ℤ) (ps:List (ℕ× ℤ)) (hv:Zqu y ps)
    (hS:∀ p≤ ps.length,1≤(Zs7 y ps p).1∧(Zs7 y ps p).1≤ n/2)
    (hE : ∀ p ≤ ps.length, Blk n ε ξ (Zs7 y ps p).1 (Zs7 y ps p).2 →
      Zqo n ε ξ (Zs7 y ps p) < K*4^ p)
    (hW:cnt (Zqy n ε ξ) (y :: ps) < W₀) :
    ∀ R i (lam : ℤ), i ≤ ps.length → (lam : ℝ) ≤ (Zs7 y ps i).2 + 2 * K * 4 ^ i →
      Zs2 K W₀ i R≤ ps.length→ R≤ Zqg n ε ξ lam (ps.drop i):=by
  have Zst:∀ e≤ ps.length,Blk n ε ξ (Zs7 y ps e).1 (Zs7 y ps e).2 →
      ((Zsy n ε ξ (Zs7 y ps e).1 (Zs7 y ps e).2:ℤ):ℝ) ≤
        (Zs7 y ps e).2+2* K*4^ e:=by
    intro e he hB
    have h1:=(Zk0 hn hξ qb hε hB).2
    have h2:=hE e he hB
    nlinarith
  intro R
  induction R with
  | zero=>intros; exact Nat.zero_le _
  | succ R ih =>
    intro i lam hi qon hτ
    set T:=ps.length with hT
    set d:=K*4^ i with hd
    have hτ':Zs2 K W₀ (i+ d+ W₀) R≤ T:=hτ
    have hge:=Zpq K W₀ R (i+ d+ W₀)
    have hd1:1≤ d:=Nat.one_le_iff_ne_zero.mpr (by positivity)
    obtain ⟨q, hq1, hq2, hqB⟩ : ∃ q, i + d ≤ q ∧ q < i + d + W₀ ∧
        Blk n ε ξ (Zs7 y ps q).1 (Zs7 y ps q).2:=by
      by_contra hcon
      push Not at hcon
      have : W₀ ≤ cnt (Zqy n ε ξ) (y :: ps) := by
        rw [Zli]
        calc W₀ = ∑ p ∈ Ico (i + d) (i + d + W₀), 1 := by simp
          _ ≤ ∑ p ∈ Ico (i + d) (i + d + W₀),
              (if Zqy n ε ξ (Zs7 y ps p) then 1 else 0):=by
            apply Finset.sum_le_sum
            intro p hp
            have hp':=Finset.mem_Ico.mp hp
            have hw:Zqy n ε ξ (Zs7 y ps p):=Zjo.mpr
              ⟨(hS p (by omega)).1,(hS p (by omega)).2,hcon p hp'.1 hp'.2⟩
            simp [hw]
          _ ≤ ∑ p ∈ range (T + 1), (if Zqy n ε ξ (Zs7 y ps p) then 1 else 0) := by
            apply Finset.sum_le_sum_of_subset
            intro p hp; simp only [Finset.mem_Ico] at hp; simp only [Finset.mem_range]; omega
      omega
    have hlq : lam < (Zs7 y ps q).2 := by
      have h:=(Znk ps y hv i q (by omega) (by omega)).2
      have h':((Zs7 y ps i).2:ℝ)+3*((q- i:ℕ):ℝ)≤(Zs7 y ps q).2:=by
        exact_mod_cast h
      have hqi:(d:ℝ)≤((q- i:ℕ):ℝ):=by exact_mod_cast (by omega:d≤ q- i)
      have hd':(1:ℝ)≤ d:=by exact_mod_cast hd1
      have:(d:ℝ)= K*4^ i:=by rw [hd]; push_cast; ring
      have:((lam:ℤ):ℝ) < (Zs7 y ps q).2:=by nlinarith
      exact_mod_cast this
    have visit : ∀ e, i < e → e ≤ q → Blk n ε ξ (Zs7 y ps e).1 (Zs7 y ps e).2 →
        R≤ Zqg n ε ξ (Zsy n ε ξ (Zs7 y ps e).1 (Zs7 y ps e).2) (ps.drop e) :=
      fun e h1 h2 hB => ih e _ (by omega) (Zst e (by omega) hB)
        (le_trans (Zm1 K W₀ R e (i+ d+ W₀) (by omega)) hτ')
    have inner : ∀ k i', i ≤ i' → i' < q → q - 1 - i' = k →
        R+1≤ Zqg n ε ξ lam (ps.drop i'):=by
      intro k
      induction k with
      | zero =>
        intro i' h1 h2 h3
        have he:i'+1= q:=by omega
        rw [Zin ps y i' (by omega)]
        simp only [Zqg]
        rw [he,if_pos ⟨hqB,hlq⟩]
        exact Nat.add_le_add_right (visit q (by omega) le_rfl hqB) 1
      | succ k ihk =>
        intro i' h1 h2 h3
        rw [Zin ps y i' (by omega)]
        simp only [Zqg]
        split_ifs with hc
        · exact Nat.add_le_add_right (visit (i'+1) (by omega) (by omega) hc.1) 1
        · exact ihk (i'+1) (by omega) (by omega) (by omega)
    exact inner (q-1- i) i le_rfl (by omega) rfl
theorem Zn1 (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
    {K W₀:ℕ} (hK:1≤ K) (y:ℕ× ℤ) (ps:List (ℕ× ℤ)) (hv:Zqu y ps)
    (hS:∀ p≤ ps.length,1≤(Zs7 y ps p).1∧(Zs7 y ps p).1≤ n/2)
    (hE:∀ p≤ ps.length,Blk n ε ξ (Zs7 y ps p).1 (Zs7 y ps p).2 →
     Zqo n ε ξ (Zs7 y ps p) < K*4^ p)
    (hW:cnt (Zqy n ε ξ) (y :: ps) < W₀) (R:ℕ) (hτ:Zs2 K W₀ 0 R≤ ps.length) :
    Real.exp (ε* R)* Real.exp (-(W₀:ℝ))≤ Zqv n ε ξ y.1 y.2 R ps:=by
  have hc:(cnt (Zqy n ε ξ) ps:ℝ)≤ W₀:=by
    have:=Zkq (Zqy n ε ξ) y ps
    exact_mod_cast (by omega:cnt (Zqy n ε ξ) ps≤ W₀)
  have qet:Real.exp (-(W₀:ℝ))≤ Real.exp (-(cnt (Zqy n ε ξ) ps:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hTC:=Zma hn hξ qb hε hK y ps hv hS hE hW
  unfold Zqv
  split_ifs with h
  · have hy0:Zs7 y ps 0= y:=Znp y ps
    have hB:Blk n ε ξ (Zs7 y ps 0).1 (Zs7 y ps 0).2:=by rw [hy0]; exact h.1
    have h1:=(Zk0 hn hξ qb hε h.1).2
    have h2:=hE 0 (Nat.zero_le _) hB
    rw [hy0] at h2
    have Zst:((Zsy n ε ξ y.1 y.2:ℤ):ℝ)≤(Zs7 y ps 0).2+2* K*4^0:=by
     rw [hy0]; simp only [pow_zero,mul_one]; linarith
    have htc:=hTC (R-1) 0 (Zsy n ε ξ y.1 y.2) (Nat.zero_le _) Zst
     (le_trans (by have:=Zi1 K W₀ (R-1) 0; rwa [Nat.sub_add_cancel h.2] at this) hτ)
    rw [List.drop_zero] at htc
    have hz:=Zrw ps (Zsy n ε ξ y.1 y.2) (R-1) htc
    have e:Real.exp (ε* R)= Real.exp ε* Real.exp (ε*((R-1:ℕ):ℝ)):=by
     rw [← Real.exp_add,Nat.cast_sub h.2]; push_cast; ring_nf
    rw [e,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    calc Real.exp (ε*((R-1:ℕ):ℝ))* Real.exp (-(W₀:ℝ))
        ≤ Real.exp (ε*((R-1:ℕ):ℝ))* Real.exp (-(cnt (Zqy n ε ξ) ps:ℝ)) :=
          mul_le_mul_of_nonneg_left qet (Real.exp_pos _).le
     _≤ _:=hz
  · have Zst:((y.2:ℤ):ℝ)≤(Zs7 y ps 0).2+2* K*4^0:=by
     rw [Znp]; have:(0:ℝ)≤2* K*4^0:=by positivity
     linarith
    have htc:=hTC R 0 y.2 (Nat.zero_le _) Zst hτ
    rw [List.drop_zero] at htc
    have hz:=Zrw ps y.2 R htc
    calc Real.exp (ε* R)* Real.exp (-(W₀:ℝ))
        ≤ Real.exp (ε* R)* Real.exp (-(cnt (Zqy n ε ξ) ps:ℝ)) :=
          mul_le_mul_of_nonneg_left qet (Real.exp_pos _).le
     _≤ _:=hz
open Classical in
noncomputable def Zq6 (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (S:ℝ) (j:ℕ) (l:ℤ):ℝ :=
 if Blk n ε ξ j l∧ S≤ Zqo n ε ξ (j,l) then 1 else 0
lemma Zgl (S:ℝ) (j:ℕ) (l:ℤ):0≤ Zq6 n ε ξ S j l∧ Zq6 n ε ξ S j l≤1:=by
 unfold Zq6; split_ifs <;> norm_num
noncomputable def Zq4 (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (K W₀ R j₀:ℕ) (M:ℝ)
  (y:ℕ× ℤ) (ps:List (ℕ× ℤ)):ℝ :=
 Real.exp (-ε^3* W₀)+ Zqs j₀ M (Zs7 y ps ps.length).1 +
  ∑ p∈ range (ps.length+1),Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2 +
  Real.exp (W₀- ε* R)* Zqv n ε ξ y.1 y.2 R ps
theorem Znv (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
     {K W₀ R:ℕ} (hK:1≤ K) (j₀:ℕ) (M:ℝ) (hjM:(j₀:ℝ)+9/10* M≤((n/2:ℕ):ℝ))
     (y:ℕ× ℤ) (hy:j₀ < y.1) (ps:List (ℕ× ℤ)) (hv:Zqu y ps)
     (hτ:Zs2 K W₀ 0 R≤ ps.length) :
     ((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod≤ Zq4 n ε ξ K W₀ R j₀ M y ps:=by
   unfold Zq4
   set T:=ps.length with hT
   obtain ⟨P0,P1⟩:=Zey n qb.le ξ (y :: ps)
   have hz:=(Zgj (n:=n) (ξ:=ξ) qb.le y R ps).1
   have hf:=Zg0 j₀ M (Zs7 y ps T).1
   have hs:0≤∑ p∈ range (T+1),Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2 :=
     Finset.sum_nonneg fun p _=>(Zgl _ _ _).1
   have he1:0≤ Real.exp (-ε^3* W₀):=(Real.exp_pos _).le
   have hez:0≤ Real.exp (W₀- ε* R)* Zqv n ε ξ y.1 y.2 R ps :=
     mul_nonneg (Real.exp_pos _).le hz
   by_cases hc:W₀≤ cnt (Zqy n ε ξ) (y :: ps)
   · have:((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod≤ Real.exp (-ε^3* W₀):=by
       rw [Zk8]
       have h0:=Real.exp_pos (-ε^3)
       have h1:Real.exp (-ε^3)≤1:=by
        rw [Real.exp_le_one_iff]; have:=pow_nonneg qb.le 3; linarith
       calc Real.exp (-ε^3)^ cnt (fun q=>Zql n ε ξ q.1 q.2) (y :: ps)
          ≤ Real.exp (-ε^3)^ W₀:=pow_le_pow_of_le_one h0.le h1 hc
        _= Real.exp (-ε^3* W₀):=by rw [← Real.exp_nat_mul]; ring_nf
     linarith
   push Not at hc
   by_cases qcr:Zqs j₀ M (Zs7 y ps T).1=1
   · rw [qcr]; linarith
   have hfar0:(Zs7 y ps T).1≤ n/2:=by
     unfold Zqs at qcr
     split_ifs at qcr with h
     · exact absurd rfl qcr
     · push Not at h
       have:((Zs7 y ps T).1:ℝ) < ((n/2:ℕ):ℝ):=by linarith
       exact_mod_cast this.le
   by_cases q7:∃ p≤ T,Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2=1
   · obtain ⟨p,hp,hb⟩:=q7
     have:Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2 ≤
        ∑ p∈ range (T+1),Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2 :=
       Finset.single_le_sum (f:=fun p=>Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1
        (Zs7 y ps p).2) (fun p _=>(Zgl _ _ _).1) (Finset.mem_range.mpr (by omega))
     linarith
   push Not at q7
   have hS:∀ p≤ T,1≤(Zs7 y ps p).1∧(Zs7 y ps p).1≤ n/2:=by
     intro p hp
     have h1:=(Znk ps y hv 0 p (Nat.zero_le _) hp).1
     have h2:=(Znk ps y hv p T hp le_rfl).1
     rw [Znp] at h1
     constructor <;> omega
   have hE:∀ p≤ T,Blk n ε ξ (Zs7 y ps p).1 (Zs7 y ps p).2 →
       Zqo n ε ξ (Zs7 y ps p) < K*4^ p:=by
     intro p hp hB
     have:=q7 p hp
     unfold Zq6 at this
     by_contra q9
     push Not at q9
     exact this (if_pos ⟨hB,q9⟩)
   have hzs:=Zn1 hn hξ qb hε hK y ps hv hS hE hc R hτ
   have hone:1≤ Real.exp (W₀- ε* R)* Zqv n ε ξ y.1 y.2 R ps:=by
     have e:Real.exp (W₀- ε* R)*(Real.exp (ε* R)* Real.exp (-(W₀:ℝ)))=1:=by
       rw [← Real.exp_add,← Real.exp_add]; ring_nf; exact Real.exp_zero
     rw [← e]
     exact mul_le_mul_of_nonneg_left hzs (Real.exp_pos _).le
   linarith
end
end TaoCollatz
end Tao_Sec7Case3White

section Tao_Sec7Case3Final
open Finset Filter Topology
namespace TaoCollatz
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
noncomputable def Zpr (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (K W₀ R j₀:ℕ) (M:ℝ) (T:ℕ)
  (y:ℕ× ℤ) (ps:List (ℕ× ℤ)):ℝ :=
 Real.exp (-ε^3* W₀)+ Zqs j₀ M (Zs7 y ps T).1 +
  ∑ p∈ range (T+1),Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2 +
  Real.exp (W₀- ε* R)* Zqv n ε ξ y.1 y.2 R ps
theorem Zii (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
     {c₀:ℝ} (hW:Zm6 ε c₀) (hεc:Real.exp ε*(1-(1- Real.exp (-1))* c₀)≤1)
     {K W₀ R T:ℕ} (hK:1≤ K) (hτ:Zs2 K W₀ 0 R≤ T) (j₀:ℕ) (M:ℝ)
     (hjM:(j₀:ℝ)+9/10* M≤((n/2:ℕ):ℝ)) (L l₀:ℤ) :
     fpE (Zq7 n ε ξ (T+1) (fun _ _=>1)) L j₀ l₀ ≤
      Real.exp (-ε^3* W₀)+ Real.exp (W₀- ε* R)* Real.exp ε +
      fpE (Zsf T (fun j' _=>Zqs j₀ M j')) L j₀ l₀ +
      ∑ p∈ range (T+1),fpE (Zsf p (Zq6 n ε ξ (K*4^ p))) L j₀ l₀:=by
  set c₁:=Real.exp (-ε^3* W₀) with hc₁
  set cz:=Real.exp (W₀- ε* R) with hcz
  set c:=c₁+ cz* Real.exp ε with hc
  have qo5:0≤ c₁:=(Real.exp_pos _).le
  have qd5:0≤ cz:=(Real.exp_pos _).le
  have qt:0≤ c:=by positivity
  set far:ℕ→ ℤ→ ℝ:=fun j' _=>Zqs j₀ M j' with qcr
  set big:ℕ→ ℕ→ ℤ→ ℝ:=fun p=>Zq6 n ε ξ (K*4^ p) with q7
  have far0:∀ j' l',0≤ far j' l':=fun j' _=>(Zg0 j₀ M j').1
  have far1:∀ j' l',far j' l'≤1:=fun j' _=>(Zg0 j₀ M j').2
  have bigb:∀ p j' l',0≤ big p j' l'∧ big p j' l'≤1:=fun p j' l'=>Zgl _ _ _
  have itF:=Zig far0 far1 T
  have itB:∀ p j' l',0≤ Zsf p (big p) j' l'∧ Zsf p (big p) j' l'≤1 :=
     fun p=>Zig (fun a b=>(bigb p a b).1) (fun a b=>(bigb p a b).2) p
  set S:ℕ→ ℤ→ ℝ:=fun j' l'=>∑ p∈ range (T+1),Zsf p (big p) j' l' with hS
  have S0:∀ j' l',0≤ S j' l':=fun j' l'=>Finset.sum_nonneg fun p _=>(itB p j' l').1
  have S1:∀ j' l',S j' l'≤ T+1:=fun j' l'=>by
     have:S j' l'≤∑ p∈ range (T+1),(1:ℝ):=Finset.sum_le_sum fun p _=>(itB p j' l').2
     simpa using this
  have hpt:∀ j' l',j₀ < j' →
      Zq7 n ε ξ (T+1) (fun _ _=>1) j' l'≤ c+(Zsf T far j' l'+ S j' l'):=by
     intro j' l' qp
     set y:ℕ× ℤ:=(j',l') with hy
     have e1:Zq7 n ε ξ (T+1) (fun _ _=>1) j' l' =
        Zse T (fun ps=>((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod) j' l' :=
      Zba n ε ξ T y
     have hzb:=fun ps=>Zgj (n:=n) (ξ:=ξ) qb.le y R ps
     have hfl:∀ ps:List (ℕ× ℤ),0≤ Zqs j₀ M (Zs7 y ps T).1 ∧
        Zqs j₀ M (Zs7 y ps T).1≤1:=fun ps=>Zg0 _ _ _
     have hsl:∀ ps:List (ℕ× ℤ),
        0≤∑ p∈ range (T+1),Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2 ∧
        ∑ p∈ range (T+1),Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2≤ T+1:=by
      intro ps
      refine ⟨Finset.sum_nonneg fun p _=>(Zgl _ _ _).1,?_⟩
      have:∑ p∈ range (T+1),Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2 ≤
           ∑ p∈ range (T+1),(1:ℝ):=Finset.sum_le_sum fun p _=>(Zgl _ _ _).2
      simpa using this
     have qh:Zse T (fun ps=>((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod) y.1 y.2 ≤
        Zse T (Zpr n ε ξ K W₀ R j₀ M T y) y.1 y.2:=by
      refine Zdl (B:=1) (B':=c₁+1+(T+1)+ cz* Real.exp (ε* R)) T _ _
        (fun ps=>Zey n qb.le ξ _) (fun ps=>?_) y (fun ps q2 hv=>?_)
      · unfold Zpr
        have h1:=hfl ps; have h2:=hsl ps
        have h3:=mul_nonneg qd5 (hzb ps).1
        have h4:=mul_le_mul_of_nonneg_left (hzb ps).2 qd5
        exact ⟨by linarith [h1.1,h2.1],by linarith [h1.2,h2.2]⟩
      · have h:=Znv hn hξ qb hε hK j₀ M hjM y qp ps hv (q2 ▸ hτ)
        unfold Zq4 at h; unfold Zpr; rw [← q2]; exact h
     have qac:Zse T (Zpr n ε ξ K W₀ R j₀ M T y) y.1 y.2 =
        c₁+ Zsf T far j' l'+ S j' l'+ cz* Zse T (Zqv n ε ξ y.1 y.2 R) j' l':=by
      unfold Zpr
      rw [Zmr (B:=c₁+1+(T+1)) (B':=cz* Real.exp (ε* R)) T _ _
        (fun ps=>⟨by linarith [(hfl ps).1,(hsl ps).1],by linarith [(hfl ps).2,(hsl ps).2]⟩)
        (fun ps=>⟨mul_nonneg qd5 (hzb ps).1,mul_le_mul_of_nonneg_left (hzb ps).2 qd5⟩)]
      rw [Zmr (B:=c₁+1) (B':=T+1) T _ _
        (fun ps=>⟨by linarith [(hfl ps).1],by linarith [(hfl ps).2]⟩) hsl]
      rw [Zmr (B:=c₁) (B':=1) T _ _ (fun _=>⟨qo5,le_rfl⟩) hfl]
      rw [Zju,Zly,
        Znd (range (T+1)) T
           (fun p ps=>Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2)
           (fun p ps=>Zgl _ _ _)]
      have hf:Zse T (fun ps=>Zqs j₀ M (Zs7 y ps T).1) y.1 y.2= Zsf T far j' l' :=
        (Zfs far T T le_rfl y).symm
      have hs:∑ p∈ range (T+1),Zse T
           (fun ps=>Zq6 n ε ξ (K*4^ p) (Zs7 y ps p).1 (Zs7 y ps p).2) y.1 y.2 =
           S j' l':=by
        simp only [hS]
        refine Finset.sum_congr rfl fun p hp=>?_
        exact (Zfs (big p) T p (by simp at hp; omega) y).symm
      rw [hf,hs]
     have h79:=Zqn qb.le hn hξ hW hεc T R j' l'
     have:Zse T (Zpr n ε ξ K W₀ R j₀ M T y) y.1 y.2≤ c+(Zsf T far j' l'+ S j' l'):=by
      rw [qac]
      have:=mul_le_mul_of_nonneg_left h79 qd5
      linarith
     rw [e1]; exact qh.trans this
  set G:ℕ→ ℤ→ ℝ:=fun j' l' =>
     if j₀ < j' then Zq7 n ε ξ (T+1) (fun _ _=>1) j' l' else 0 with hG
  have bst:=Zg6 (n:=n) (ξ:=ξ) qb.le (g:=fun _ _=>(1:ℝ))
     (fun _ _=>zero_le_one) (fun _ _=>le_rfl) (T+1)
  have G0:∀ j' l',0≤ G j' l'∧ G j' l'≤1:=fun j' l'=>by
     simp only [hG]; split_ifs
     · exact bst j' l'
     · exact ⟨le_rfl,zero_le_one⟩
  have e2:fpE (Zq7 n ε ξ (T+1) (fun _ _=>1)) L j₀ l₀= fpE G L j₀ l₀ :=
     Zh1 L j₀ l₀ (fun j' l' hj=>by simp [hG,hj])
  set H:ℕ→ ℤ→ ℝ:=fun j' l'=>Zsf T far j' l'+ S j' l' with hH
  have H0:∀ j' l',0≤ H j' l'∧ H j' l'≤1+(T+1):=fun j' l' =>
     ⟨add_nonneg (itF j' l').1 (S0 j' l'),add_le_add (itF j' l').2 (S1 j' l')⟩
  have qpy:∀ j' l',G j' l'≤ c+ H j' l':=fun j' l'=>by
     simp only [hG,hH]; split_ifs with hj
     · exact hpt j' l' hj
     · have:=(H0 j' l').1; linarith
  have hT0:(0:ℝ)≤ T:=T.cast_nonneg
  have hT1:(1:ℝ)≤1+(T+1):=by linarith
  have qal:=Zn3 (B:=1) (B':=max c 1+(1+(T+1))) le_rfl
     (by have:=le_max_right c 1; linarith) (fun a b=>(G0 a b).1) (fun a b=>(G0 a b).2)
     (fun a b=>add_nonneg qt (H0 a b).1)
     (fun a b=>add_le_add (le_max_left c 1) (H0 a b).2) qpy L j₀ l₀
  have qg8:fpE (fun j' l'=>c+ H j' l') L j₀ l₀= c+ fpE H L j₀ l₀:=by
     rw [Zov (g:=fun _ _=>c) (B:=max c 1) (B':=1+(T+1)) (le_max_right _ _) hT1
      (fun _ _=>qt) (fun _ _=>le_max_left _ _) (fun a b=>(H0 a b).1) (fun a b=>(H0 a b).2),
      Zn2]
  have qlm:fpE H L j₀ l₀= fpE (Zsf T far) L j₀ l₀+ fpE S L j₀ l₀ :=
     Zov (B:=1) (B':=T+1) le_rfl (by linarith)
      (fun a b=>(itF a b).1) (fun a b=>(itF a b).2) S0 S1 L j₀ l₀
  have qg:fpE S L j₀ l₀=∑ p∈ range (T+1),fpE (Zsf p (big p)) L j₀ l₀ :=
     Zp3 (range (T+1)) (fun p=>Zsf p (big p)) (fun p a b=>(itB p a b).1)
      (fun p a b=>(itB p a b).2) L j₀ l₀
  rw [e2]
  calc fpE G L j₀ l₀≤ fpE (fun j' l'=>c+ H j' l') L j₀ l₀:=qal
     _= c+(fpE (Zsf T far) L j₀ l₀+∑ p∈ range (T+1),fpE (Zsf p (big p)) L j₀ l₀):=by
        rw [qg8,qlm,qg]
     _= _:=by simp only [hc,q7]; ring
end
def Zpm (ε:ℝ):Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∃ C₀ : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ξ : ZMod (3 ^ n), ¬ (3 ∣ ξ.val) →
    ∀ m:ℕ,C₀≤ m→ m+1≤ n/2→∀ l:ℤ,Zni n ε ξ m l →
    ∀ (p : ℕ) (S a : ℝ), 1 ≤ S → S ≤ ((m : ℝ) + 1) ^ (2 / 5 : ℝ) →
      (p:ℝ)≤((m:ℝ)+1)^(1/10:ℝ)→1≤ a →
      fpE (Zsf p (Zq6 n ε ξ S)) (Zsy n ε ξ (n / 2 - (m + 1)) l) (n / 2 - (m + 1)) l ≤
        C* a^2*(1+ p)/ S+ C* Real.exp (-(c* a^2*(1+ p)))
lemma Zx (p:ℕ):(1+(p:ℝ))/4^ p≤(1/2)^ p:=by
 have h1:(1+(p:ℝ))≤2^ p:=by
  have:=Nat.lt_two_pow_self (n:=p)
  have:((p+1:ℕ):ℝ)≤((2^ p:ℕ):ℝ):=by exact_mod_cast this
  push_cast at this; linarith
 rw [div_le_iff₀ (by positivity),show (4:ℝ)^ p=2^ p*2^ p by
  rw [← mul_pow]; norm_num,← mul_assoc,← mul_pow]
 norm_num; exact h1
set_option maxHeartbeats 1000000 in
theorem Ziw {ε:ℝ} (qb:0 < ε) (hε:18* ε≤1/100) {c₀:ℝ}
   (hWE:Zm6 ε c₀) (hεc:Real.exp ε*(1-(1- Real.exp (-1))* c₀)≤1)
   (qaj:Zpm ε) (hT:Zo9 ε):Zml ε:=by
  intro A hA
  set δ:ℝ:=(10:ℝ)^(-A-1) with hδ
  have hδ0:0 < δ:=by positivity
  have hδ1:δ≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  obtain ⟨C,c,hc,C₁,qaj⟩:=qaj
  set C':=max C 0 with hC'
  have qky:0≤ C':=le_max_right _ _
  set X:ℝ:=Real.log (32*(C'+1)/ δ)+1 with hX
  set q:ℝ:=Real.exp (-X) with hq
  have hq0:0 < q:=Real.exp_pos _
  have hqe:q= δ/(32*(C'+1))* Real.exp (-1):=by
   rw [hq,hX,neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (by positivity)]
   field_simp
  have he1:Real.exp (-1)≤1:=by rw [Real.exp_le_one_iff]; norm_num
  have hq2 : q ≤ 1 / 2 := by
   rw [hqe]
   have:δ/(32*(C'+1))≤1/32:=by
      rw [div_le_iff₀ (by positivity)]; nlinarith
   nlinarith [Real.exp_pos (-1)]
  have hCq:2* C'* q≤ δ/8:=by
   rw [hqe]
   have h1:C'/(C'+1)≤1:=by rw [div_le_one (by positivity)]; linarith
   have : 2 * C' * (δ / (32 * (C' + 1)) * Real.exp (-1)) =
        δ/16*(C'/(C'+1))* Real.exp (-1):=by field_simp; ring
   rw [this]
   have:δ/16*(C'/(C'+1))* Real.exp (-1)≤ δ/16*1*1:=by
      gcongr
   linarith
  have hX0:0≤ X:=by
   have:1≤32*(C'+1)/ δ:=by rw [le_div_iff₀ hδ0]; nlinarith
   have:=Real.log_nonneg this; linarith
  set a:ℝ:=Real.sqrt (max 1 (X/ c)) with ha
  have ha2:a^2= max 1 (X/ c):=Real.sq_sqrt (by positivity)
  have ha1:1≤ a:=by rw [ha]; exact Real.one_le_sqrt.mpr (le_max_left _ _)
  have hca:X≤ c* a^2:=by
   rw [ha2]
   have:X/ c≤ max 1 (X/ c):=le_max_right _ _
   rw [div_le_iff₀ hc] at this; linarith
  set K:ℕ:=⌈16* C'* a^2/ δ⌉₊+1 with hK
  have hK1:1≤ K:=by omega
  have hKr:16* C'* a^2/ δ≤ K:=by
   have:=Nat.le_ceil (16* C'* a^2/ δ)
   rw [hK]; push_cast; linarith
  have qz:(0:ℝ) < K:=by exact_mod_cast hK1
  set W₀:ℕ:=⌈Real.log (4/ δ)/ ε^3⌉₊ with hW₀
  set R:ℕ:=⌈(W₀+ ε+ Real.log (4/ δ))/ ε⌉₊ with hR
  have hW₀e : Real.exp (-ε ^ 3 * W₀) ≤ δ / 4 := by
   have h1:Real.log (4/ δ)/ ε^3≤ W₀:=Nat.le_ceil _
   have h2:Real.log (4/ δ)≤ ε^3* W₀:=by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
   calc Real.exp (-ε^3* W₀)≤ Real.exp (-Real.log (4/ δ)):=Real.exp_le_exp.mpr (by linarith)
      _= δ/4:=by rw [Real.exp_neg,Real.exp_log (by positivity)]; field_simp
  have hRe : Real.exp (W₀ - ε * R) * Real.exp ε ≤ δ / 4 := by
   have h1:(W₀+ ε+ Real.log (4/ δ))/ ε≤ R:=Nat.le_ceil _
   have h2:W₀+ ε+ Real.log (4/ δ)≤ ε* R:=by
      rw [div_le_iff₀ qb] at h1; linarith
   rw [← Real.exp_add]
   calc Real.exp (W₀- ε* R+ ε)≤ Real.exp (-Real.log (4/ δ)):=Real.exp_le_exp.mpr (by linarith)
      _= δ/4:=by rw [Real.exp_neg,Real.exp_log (by positivity)]; field_simp
  set T:ℕ:=Zs2 K W₀ 0 R with ql0
  obtain ⟨C₂,hT⟩:=hT A hA T
  have ev1:∀ᶠ m:ℕ in atTop,((m:ℝ)+1)^(-A)≤ δ/2:=by
   have : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-A)) atTop (𝓝 0) := by
      have h:=(tendsto_rpow_neg_atTop hA).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact h
   exact (tendsto_order.1 this).2 _ (by positivity) |>.mono fun m hm=>hm.le
  have ev2 : ∀ᶠ m : ℕ in atTop, (K : ℝ) * 4 ^ T ≤ ((m : ℝ) + 1) ^ (2 / 5 : ℝ) := by
   have h:=(tendsto_rpow_atTop (by norm_num:(0:ℝ) < 2/5)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
   exact h.eventually_ge_atTop _
  have ev3 : ∀ᶠ m : ℕ in atTop, (T : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / 10 : ℝ) := by
   have h:=(tendsto_rpow_atTop (by norm_num:(0:ℝ) < 1/10)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
   exact h.eventually_ge_atTop _
  obtain ⟨C₃,hC₃⟩:=eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨T+1,max (max C₁ C₂) C₃,fun n hn ξ hξ m hm qr l hD=>?_⟩
  obtain ⟨hm1,hm2,hm3⟩:=hC₃ m (le_of_max_le_right hm)
  set j₀:=n/2-(m+1) with hj₀
  set M:ℝ:=(m:ℝ)+1 with hM
  have hjM:(j₀:ℝ)+9/10* M≤((n/2:ℕ):ℝ):=by
   have:(j₀:ℝ)=((n/2:ℕ):ℝ)- M:=by rw [hj₀,Nat.cast_sub qr]; push_cast; ring
   rw [this]; have:(0:ℝ)≤ M:=by positivity
   linarith
  have hfw:=Zii (W₀:=W₀) (R:=R) (T:=T) hn hξ qb hε hWE hεc hK1 le_rfl j₀ M hjM (Zsy n ε ξ j₀ l) l
  have qla:=hT n hn ξ hξ m (le_trans (le_max_right _ _) (le_of_max_le_left hm)) qr l hD
  have qj : ∀ p ∈ range (T + 1),
      fpE (Zsf p (Zq6 n ε ξ (K * 4 ^ p))) (Zsy n ε ξ j₀ l) j₀ l ≤
        C'* a^2/ K*(1/2)^ p+ C'* q*(1/2)^ p:=by
   intro p hp
   have hpT:p≤ T:=by simp at hp; omega
   have hS1:(1:ℝ)≤ K*4^ p:=by
      have:(1:ℝ)≤ K:=by exact_mod_cast hK1
      have:(1:ℝ)≤4^ p:=one_le_pow₀ (by norm_num)
      nlinarith
   have hS2:(K:ℝ)*4^ p≤ M^(2/5:ℝ):=by
      refine le_trans ?_ hm2
      have:(4:ℝ)^ p≤4^ T:=pow_le_pow_right₀ (by norm_num) hpT
      exact mul_le_mul_of_nonneg_left this qz.le
   have hp2:(p:ℝ)≤ M^(1/10:ℝ):=le_trans (by exact_mod_cast hpT) hm3
   have h:=qaj n hn ξ hξ m (le_trans (le_max_left _ _) (le_of_max_le_left hm)) qr l hD
      p (K*4^ p) a hS1 hS2 hp2 ha1
   refine h.trans (add_le_add ?_ ?_)
   ·
      have h4:=Zx p
      have e:C* a^2*(1+ p)/(K*4^ p)= C* a^2/ K*((1+ p)/4^ p):=by
        field_simp
      rw [e]
      have hC:C* a^2/ K≤ C'* a^2/ K:=by
        gcongr; exact le_max_left _ _
      have hC0:0≤ C'* a^2/ K:=by positivity
      have h40:0≤(1+(p:ℝ))/4^ p:=by positivity
      calc C * a ^ 2 / K * ((1 + p) / 4 ^ p) ≤ C' * a ^ 2 / K * ((1 + p) / 4 ^ p) :=
            mul_le_mul_of_nonneg_right hC h40
        _≤ C'* a^2/ K*(1/2)^ p:=mul_le_mul_of_nonneg_left h4 hC0
   ·
      have h1 : Real.exp (-(c * a ^ 2 * (1 + p))) ≤ q * q ^ p := by
        rw [hq,← Real.exp_nat_mul,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h0:X*(1+ p)≤ c* a^2*(1+ p) :=
          mul_le_mul_of_nonneg_right hca (by positivity)
        have e0 : -(X*(1+ p)) = -X+(p:ℝ) * -X:=by ring
        linarith
      have h2:q* q^ p≤ q*(1/2)^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hq2 p) hq0.le
      have h3:C* Real.exp (-(c* a^2*(1+ p)))≤ C'* Real.exp (-(c* a^2*(1+ p))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      calc C * Real.exp (-(c * a ^ 2 * (1 + p))) ≤ C' * (q * (1 / 2) ^ p) :=
            h3.trans (mul_le_mul_of_nonneg_left (h1.trans h2) qky)
        _= C'* q*(1/2)^ p:=by ring
  have qbc:=sum_geometric_two_le (T+1)
  have qg : ∑ p ∈ range (T + 1),
      fpE (Zsf p (Zq6 n ε ξ (K*4^ p))) (Zsy n ε ξ j₀ l) j₀ l≤ δ/8+ δ/8:=by
   refine (Finset.sum_le_sum qj).trans ?_
   rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
   have hA1:0≤ C'* a^2/ K:=by positivity
   have hA2:C'* a^2/ K*2≤ δ/8:=by
      rw [div_mul_eq_mul_div,div_le_iff₀ qz]
      rw [div_le_iff₀ hδ0] at hKr; nlinarith
   have hB2:C'* q*2≤ δ/8:=by linarith
   have:=mul_le_mul_of_nonneg_left qbc hA1
   have:=mul_le_mul_of_nonneg_left qbc (mul_nonneg qky hq0.le)
   linarith
  have htail':fpE (Zsf T (fun j' _=>Zqs j₀ M j')) (Zsy n ε ξ j₀ l) j₀ l≤ δ/4:=by
   refine qla.trans ?_
   have:((m:ℝ)+1)^(-A)≤ δ/2:=hm1
   linarith
  calc fpE (Zq7 n ε ξ (T+1) (fun _ _=>1)) (Zsy n ε ξ j₀ l) j₀ l
      ≤ δ / 4 + δ / 4 + δ / 4 + (δ / 8 + δ / 8) := by
        refine hfw.trans ?_
        gcongr
   _= δ:=by ring
theorem Zea {ε:ℝ} (qb:0 < ε) (hε:18* ε≤1/100) {c₀:ℝ}
  (hWE:Zm6 ε c₀) (hεc:Real.exp ε*(1-(1- Real.exp (-1))* c₀)≤1)
  (qaj:Zpm ε) (hT:Zo9 ε):Zsj ε :=
 Zc qb (Ziw qb hε hWE hεc qaj hT) hT
end TaoCollatz
end Tao_Sec7Case3Final

section Tao_Sec7Case3Close
open Finset Filter Topology
namespace TaoCollatz
theorem Zfl {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100) :
  Zm6 ε (1/2):=by
 intro n hn ξ hξ j l hB
 exact Zlj hn hξ qb le_rfl qi hB
lemma Zgv {ε:ℝ} (qb:0≤ ε) (hε:ε≤1/100) :
  Real.exp ε*(1-(1- Real.exp (-1))*(1/2))≤1:=by
 have he:Real.exp (-1) < 0.368:=by
  rw [Real.exp_neg]
  have:=Real.exp_one_gt_d9
  rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith
 have h1:Real.exp ε* Real.exp (-ε)=1:=by rw [← Real.exp_add]; simp
 have h2:1- ε≤ Real.exp (-ε):=by have:=Real.add_one_le_exp (-ε); linarith
 have qd:=Real.exp_pos ε
 have h3:Real.exp ε*(1- ε)≤1:=by nlinarith
 have h4:1-(1- Real.exp (-1))*(1/2)≤1- ε:=by linarith
 calc Real.exp ε*(1-(1- Real.exp (-1))*(1/2))≤ Real.exp ε*(1- ε) :=
       mul_le_mul_of_nonneg_left h4 qd.le
  _≤1:=h3
theorem Zcg {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (qaj:Zpm ε) (hT:Zo9 ε):Zsj ε:=by
 have hε:ε≤1/100:=Zc5 qb qi
 have h18:18* ε≤1/100:=by
  have:(18:ℝ)≤18^121:=le_self_pow₀ (by norm_num) (by norm_num)
  nlinarith
 exact Zea qb h18 (Zfl qb qi) (Zgv qb.le hε) qaj hT
theorem Zd {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (h5:Zdx) (qaj:Zpm ε) (hT:Zo9 ε):TaoTheorem :=
 Zn qb qi h5 (Zcg qb qi qaj hT)
theorem Zah {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (qaj:Zpm ε) (hT:Zo9 ε):TaoTheorem :=
 Zd qb qi Zes qaj hT
end TaoCollatz
end Tao_Sec7Case3Close

section Tao_Sec7Case3Tail
open Finset Filter Topology
namespace TaoCollatz
theorem Zau {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} (hn:1≤ n)
  (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100) {j:ℕ} {l:ℤ}
  (hB:Blk n ε ξ j l) :
  (Zsa n ε ξ j l:ℝ)* Real.log 2 < (((n/2:ℕ):ℝ)- j)* Real.log 9:=by
 have h74:=Zp5 hn hξ qb (ρ:=1) le_rfl (by norm_num; linarith) (j,l) hB
 obtain ⟨qak,qn,qn6, -⟩:=h74
 set c:=Znq n ε ξ (j,l) with hc
 set s:=Zqo n ε ξ (j,l) with hs
 have hl9:0 < Real.log 9:=Real.log_pos (by norm_num)
 unfold Zry tri at qak
 obtain ⟨h1,h2,h3⟩:=qak
 set a:ℕ:=⌊s/ Real.log 9⌋₊ with ha
 have ha1:(a:ℝ)* Real.log 9≤ s:=by
  have:=Nat.floor_le (div_nonneg qn hl9.le)
  rw [← ha] at this
  rwa [le_div_iff₀ hl9] at this
 have ha2:s < ((a:ℝ)+1)* Real.log 9:=by
  have:=Nat.lt_floor_add_one (s/ Real.log 9)
  rw [← ha] at this
  rwa [div_lt_iff₀ hl9] at this
 have hq:(c.1+ a,c.2)∈ Zry n ε ξ (j,l):=by
  unfold Zry tri
  refine ⟨Nat.le_add_right _ _,le_rfl,?_⟩
  simp only [sub_self,zero_mul,add_zero]
  push_cast
  linarith
 have qb9:=(qn6 _ hq).2.1
 have hN:c.1+ a+1≤ n/2:=by simp only at qb9; omega
 have hNr:((c.1:ℝ)+ a+1)≤((n/2:ℕ):ℝ):=by exact_mod_cast hN
 have hj:((c.1:ℕ):ℝ)≤ j:=by exact_mod_cast h1
 unfold Zsa
 rw [← hc]
 push_cast
 have e:((j,l).1:ℝ)= j:=rfl
 have e2:((j,l).2:ℝ)= l:=rfl
 rw [e,e2] at h3
 nlinarith
end TaoCollatz
end Tao_Sec7Case3Tail

section Tao_Sec7WalkTail
open Finset Filter Topology
namespace TaoCollatz
lemma Zbn (g:ℕ→ ℤ→ ℝ) {L:ℤ} {j:ℕ} {l:ℤ} (hL:L≤ l) :
  fpE g L j l= Zr8 g j l:=by
 rw [Zqx]
 apply Zjm
 intro j' l' h
 rw [if_pos (by omega)]
section iter
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma Zhs (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
     (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') :
     ∀ p j l,Zsf p (fun j' l'=>g j' l'+ g' j' l') j l= Zsf p g j l+ Zsf p g' j l
   | 0,j,l=>rfl
   | p+1,j,l=>by
     simp only [Zsf]
     have:Zsf p (fun j' l'=>g j' l'+ g' j' l') =
       fun j' l'=>Zsf p g j' l'+ Zsf p g' j' l':=by
      funext j' l'; exact Zhs qa qc qe qf p j' l'
     have b1:=Zig qa qc p
     have b2:=Zig qe qf p
     rw [this,Zhx (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)]
lemma Zgr (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
     (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l) :
     ∀ p j l,Zsf p g j l≤ Zsf p g' j l
   | 0,j,l=>qh j l
   | p+1,j,l=>by
     simp only [Zsf]
     have b1:=Zig qa qc p
     have b2:=Zig qe qf p
     exact Zlu (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)
      (fun a b=>Zgr qa qc qe qf qh p a b) j l
end iter
def Znf (V:ℕ→ ℤ→ ℝ):Prop :=
 ∀ j l,∃ S,HasSum (fun c:ℕ=>Zp4 c* V (j+1) (l+((c+2:ℕ):ℤ))) S∧ S≤ V j l
section full
variable {g V:ℕ→ ℤ→ ℝ}
lemma Zf0 (hV0:∀ j l,0≤ V j l) (hV1:∀ j l,V j l≤1)
  (qa:∀ j l,0≤ g j l) (hgV:∀ j l,g j l≤ V j l) (hF:Znf V) (L:ℤ)
  (j:ℕ) (l:ℤ):fpE g L j l≤ V j l :=
 Zdk le_rfl qa (fun j l=>(hgV j l).trans (hV1 j l)) hV0 hV1
  (Zfw (fun _ _ _=>hgV _ _) hF) j l
lemma Zgb (hV0:∀ j l,0≤ V j l) (hV1:∀ j l,V j l≤1)
     (qa:∀ j l,0≤ g j l) (hgV:∀ j l,g j l≤ V j l) (hF:Znf V) :
     ∀ p j l,Zsf p g j l≤ V j l
   | 0,j,l=>hgV j l
   | p+1,j,l=>by
     simp only [Zsf]
     have b:=Zig qa (fun j l=>(hgV j l).trans (hV1 j l)) p
     rw [← Zbn _ (le_refl l)]
     exact Zf0 hV0 hV1 (fun a b'=>(b a b').1)
      (Zgb hV0 hV1 qa hgV hF p) hF l j l
lemma Zc3 (hV0:∀ j l,0≤ V j l) (hV1:∀ j l,V j l≤1)
  (qa:∀ j l,0≤ g j l) (hgV:∀ j l,g j l≤ V j l) (hF:Znf V) (P:ℕ) (L:ℤ)
  (j:ℕ) (l:ℤ):fpE (Zsf P g) L j l≤ V j l:=by
 have b:=Zig qa (fun j l=>(hgV j l).trans (hV1 j l)) P
 exact Zf0 hV0 hV1 (fun a b'=>(b a b').1) (Zgb hV0 hV1 qa hgV hF P) hF
  L j l
end full
noncomputable def VT (c:ℝ) (j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ):ℝ :=
 min (c*(101/100:ℝ)^(25*((j:ℤ)- j₀)-7*(l- l₀))) 1
lemma Znr {c:ℝ} (hc:0≤ c) (j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ) :
  0≤ VT c j₀ l₀ j l∧ VT c j₀ l₀ j l≤1 :=
 ⟨le_min (mul_nonneg hc (by positivity)) zero_le_one,min_le_right _ _⟩
lemma Zll :
  (101/100:ℝ)^25*(((100/101:ℝ)^7)/(2-(100/101:ℝ)^7))^2≤1:=by
 norm_num
lemma Zqi {c:ℝ} (hc:0≤ c) (j₀:ℕ) (l₀:ℤ):Znf (VT c j₀ l₀):=by
  intro j l
  set z:ℝ:=101/100 with hz
  set w:ℝ:=(100/101:ℝ)^7 with hw
  set F:ℕ→ ℤ→ ℝ:=fun j l=>c* z^(25*((j:ℤ)- j₀)-7*(l- l₀)) with hF
  have hF0:∀ j l,0≤ F j l:=fun j l=>mul_nonneg hc (by positivity)
  have qbb:∀ c':ℕ,F (j+1) (l+((c'+2:ℕ):ℤ))= F j l*(z^25* w^(c'+2)):=by
    intro c'
    simp only [hF]
    have hz0:z≠0:=by norm_num [hz]
    have e:25*(((j+1:ℕ):ℤ)- j₀)-7*(l+((c'+2:ℕ):ℤ)- l₀) =
        (25*((j:ℤ)- j₀)-7*(l- l₀))+(25+(-7)*((c'+2:ℕ):ℤ)):=by
      push_cast; ring
    rw [e,zpow_add₀ hz0,zpow_add₀ hz0,zpow_mul,zpow_natCast]
    have hw':z^(-7:ℤ)= w:=by rw [hz,hw]; norm_num
    rw [hw']
    have h25:z^(25:ℤ)= z^(25:ℕ):=by norm_cast
    rw [h25]; ring
  have hpp:=Zcv (z:=w) (by positivity) (by rw [hw]; norm_num)
  have hFs:HasSum (fun c':ℕ=>Zp4 c'* F (j+1) (l+((c'+2:ℕ):ℤ)))
      (F j l*(z^25*(w/(2- w))^2)):=by
    refine Zhw ((hpp.mul_left (z^25)).mul_left (F j l)) (fun c'=>?_) (by ring)
    rw [qbb]; ring
  have hρ:z^25*(w/(2- w))^2≤1:=by rw [hz,hw]; exact Zll
  have qh:∀ c':ℕ,Zp4 c'* VT c j₀ l₀ (j+1) (l+((c'+2:ℕ):ℤ)) ≤
      Zp4 c'* F (j+1) (l+((c'+2:ℕ):ℤ)) :=
    fun c'=>mul_le_mul_of_nonneg_left (min_le_left _ _) (Zfi c')
  have qjz:∀ c':ℕ,Zp4 c'* VT c j₀ l₀ (j+1) (l+((c'+2:ℕ):ℤ)) ≤
      Zp4 c'*1 :=
    fun c'=>mul_le_mul_of_nonneg_left (min_le_right _ _) (Zfi c')
  have hs:Summable (fun c':ℕ=>Zp4 c'* VT c j₀ l₀ (j+1) (l+((c'+2:ℕ):ℤ))) :=
    Summable.of_nonneg_of_le
      (fun c'=>mul_nonneg (Zfi c') (Znr hc j₀ l₀ _ _).1) qh hFs.summable
  refine ⟨_,hs.hasSum,le_min ?_ ?_⟩
  · calc _≤ F j l*(z^25*(w/(2- w))^2):=hasSum_le qh hs.hasSum hFs
      _≤ F j l:=mul_le_of_le_one_right (hF0 j l) hρ
  · have:=hasSum_le qjz hs.hasSum (Zfr.mul_right 1)
    simpa using this
noncomputable def VH (D:ℝ) (L l₁:ℤ) (_j:ℕ) (l:ℤ):ℝ :=
 if l₁≤ l then min (3* D*(26/25:ℝ)^(l- L)) 1 else 1
lemma Zoa {D:ℝ} (hD:0≤ D) (L l₁:ℤ) (j:ℕ) (l:ℤ) :
  0≤ VH D L l₁ j l∧ VH D L l₁ j l≤1:=by
 unfold VH; split_ifs
 · exact ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩
 · exact ⟨zero_le_one,le_rfl⟩
lemma Zlf :
  (26/25:ℝ)^3/4+3*(((26/25:ℝ)/(2-26/25))^2-1/4*(26/25)^(1+2))
      ≤ 3:=by
 norm_num
lemma Zjc {g : ℕ → ℤ → ℝ} {D : ℝ} (hD : 0 ≤ D) {L : ℤ} (qa : ∀ j l, 0 ≤ g j l)
    (hg:∀ j l,g j l≤ min (D*(26/25:ℝ)^(l- L)) 1) (j₁:ℕ) (l₁:ℤ) :
    Zr8 g j₁ l₁≤ min (3* D*(26/25:ℝ)^(l₁- L)) 1:=by
  rw [← Zbn g (le_refl l₁)]
  set y:ℝ:=26/25 with hy
  have hV0:∀ j l,0≤ VH D L l₁ j l:=fun j l=>(Zoa hD L l₁ j l).1
  have hV1:∀ j l,VH D L l₁ j l≤1:=fun j l=>(Zoa hD L l₁ j l).2
  have hg1:∀ j l,g j l≤1:=fun j l=>(hg j l).trans (min_le_right _ _)
  have hS : Zq5 g (VH D L l₁) l₁ := by
    intro j l
    have hs:Summable (fun c:ℕ=>wP c* VH D L l₁ (j+1) (l+((c+2:ℕ):ℤ))) :=
      Zeq (fun c=>hV0 _ _) (fun c=>hV1 _ _)
    refine ⟨hs,?_⟩
    have qjz : ∑' c : ℕ, wP c * VH D L l₁ (j + 1) (l + ((c + 2 : ℕ) : ℤ)) ≤ 3 / 4 := by
      have:=hs.tsum_le_tsum (fun c=>mul_le_mul_of_nonneg_left (hV1 _ _) (Zn4 c))
        (Zmw.summable.mul_right 1)
      rwa [tsum_mul_right,Zmw.tsum_eq,mul_one] at this
    have qlt:(if l₁ < l+3 then g (j+1) (l+3) else VH D L l₁ (j+1) (l+3))≤1:=by
      split_ifs
      · exact hg1 _ _
      · exact hV1 _ _
    by_cases hl:l₁≤ l
    · have qb1 : VH D L l₁ j l = min (3 * D * y ^ (l - L)) 1 := if_pos hl
      rw [qb1,if_pos (by omega)]
      rw [if_pos (by omega)] at qlt
      refine le_min ?_ (by linarith)
      have hpp:=Zcv (z:=y) (by positivity) (by rw [hy]; norm_num)
      have hw:=Zg7 hpp
      have qg : ∑' c : ℕ, wP c * VH D L l₁ (j + 1) (l + ((c + 2 : ℕ) : ℤ)) ≤
          3* D* y^(l- L)*((y/(2- y))^2-1/4* y^(1+2)):=by
        refine hasSum_le (fun c=>?_) hs.hasSum (hw.mul_left (3* D* y^(l- L)))
        have hV : VH D L l₁ (j + 1) (l + ((c + 2 : ℕ) : ℤ)) =
            min (3* D* y^(l+((c+2:ℕ):ℤ)- L)) 1:=if_pos (by omega)
        have hyp : y ^ (l + ((c + 2 : ℕ) : ℤ) - L) = y ^ (l - L) * y ^ (c + 2) := by
          rw [show l + ((c + 2 : ℕ) : ℤ) - L = (l - L) + ((c + 2 : ℕ) : ℤ) by ring,
            zpow_add₀ (by rw [hy]; norm_num),zpow_natCast]
        rw [hV]
        calc wP c * min (3 * D * y ^ (l + ((c + 2 : ℕ) : ℤ) - L)) 1
            ≤ wP c*(3* D* y^(l+((c+2:ℕ):ℤ)- L)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (Zn4 c)
          _=3* D* y^(l- L)*(wP c* y^(c+2)):=by rw [hyp]; ring
      have qpc : g (j + 1) (l + 3) ≤ D * y ^ (l - L) * y ^ 3 := by
        refine ((hg _ _).trans (min_le_left _ _)).trans_eq ?_
        rw [show l + 3 - L = (l - L) + (3 : ℕ) by push_cast; ring,
          zpow_add₀ (by rw [hy]; norm_num),zpow_natCast]
        ring
      have qds:y^3/4+3*((y/(2- y))^2-1/4* y^(1+2))≤3:=by
        rw [hy]; exact Zlf
      have hX:0≤ D* y^(l- L):=by positivity
      have:=mul_le_mul_of_nonneg_left qds hX
      have e3:y^(1+2)= y^3:=by norm_num
      rw [e3] at qg this
      calc 1 / 4 * g (j + 1) (l + 3) + ∑' c : ℕ, wP c * VH D L l₁ (j + 1) (l + ((c + 2 : ℕ) : ℤ))
          ≤ 1 / 4 * (D * y ^ (l - L) * y ^ 3) +
            3* D* y^(l- L)*((y/(2- y))^2-1/4* y^3):=by
            have:=mul_le_mul_of_nonneg_left qpc (by norm_num:(0:ℝ)≤1/4)
            exact add_le_add this qg
        _= D* y^(l- L)*(y^3/4+3*((y/(2- y))^2-1/4* y^3)):=by ring
        _≤ D* y^(l- L)*3:=this
        _=3* D* y^(l- L):=by ring
    · have qb1:VH D L l₁ j l=1:=if_neg hl
      rw [qb1]
      linarith
  have:=Zdk le_rfl qa hg1 hV0 hV1 hS j₁ l₁
  refine this.trans (le_of_eq ?_)
  exact if_pos le_rfl
lemma Zh5 {g:ℕ→ ℤ→ ℝ} {D:ℝ} (hD:0≤ D) {L:ℤ} (qa:∀ j l,0≤ g j l)
     (hg:∀ j l,g j l≤ min (D*(26/25:ℝ)^(l- L)) 1) :
     ∀ p j l,Zsf p g j l≤ min (3^ p* D*(26/25:ℝ)^(l- L)) 1
   | 0,j,l=>by simpa only [Zsf,pow_zero,one_mul] using hg j l
   | p+1,j,l=>by
     simp only [Zsf]
     have b:=Zig qa (fun j l=>(hg j l).trans (min_le_right _ _)) p
     have:=Zjc (D:=3^ p* D) (by positivity) (fun a b'=>(b a b').1)
      (Zh5 hD qa hg p) j l
     refine this.trans (le_of_eq ?_)
     congr 1; ring
lemma Zeh {g:ℕ→ ℤ→ ℝ} {D:ℝ} (hD:0 < D) {L:ℤ} (qa:∀ j l,0≤ g j l)
  (hg:∀ j l,g j l≤ min (D*(26/25:ℝ)^(l- L)) 1) (P j₀:ℕ) (l₀:ℤ)
  (hl:l₀≤ L):fpE (Zsf P g) L j₀ l₀≤28*(3^ P* D):=by
 set K:ℝ:=3^ P* D with hK
 have qz:0 < K:=by positivity
 have hit:=Zh5 hD.le qa hg P
 have b:=Zig qa (fun j l=>(hg j l).trans (min_le_right _ _)) P
 set h:ℕ→ ℤ→ ℝ:=fun j l=>Zsf P g j l/ K with hh
 have e:(fun j l=>K* h j l)= Zsf P g:=by
  funext j l; simp only [hh]; field_simp
 have h1:=Zgy (g:=h) (T:=1/ K) (fun j l=>div_nonneg (b j l).1 qz.le)
  (fun j l=>div_le_div_of_nonneg_right (b j l).2 qz.le)
  (fun j l _=>by
      simp only [hh]
      rw [div_le_iff₀ qz]
      have:=(hit j l).trans (min_le_left _ _)
      linarith) j₀ l₀ hl
 rw [← e,Zmm]
 nlinarith
lemma Ziu {b:ℝ} (hb:0 < b) (K A:ℝ) :
    ∃ C₀:ℕ,∀ m:ℕ,C₀≤ m →
      K* Real.exp (-(b*((m:ℝ)+1)))≤((m:ℝ)+1)^(-A)/4:=by
 have ht:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A b hb
 have hK:0 < 4*(|K| + 1):=by positivity
 obtain ⟨X,hX⟩:=Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (inv_pos.mpr hK)))
 refine ⟨⌈X⌉₊,fun m hm=>?_⟩
 have hx:X≤(m:ℝ)+1:=by
    have h1:=Nat.le_ceil X
    have h2:(⌈X⌉₊:ℝ)≤ m:=by exact_mod_cast hm
    linarith
 have h:=hX _ hx
 set x:ℝ:=(m:ℝ)+1 with hxdef
 have qu:0 < x:=by positivity
 have hxA:0 < x^ A:=Real.rpow_pos_of_pos qu A
 set E:=Real.exp (-(b* x)) with hE
 have hE0:0 < E:=Real.exp_pos _
 rw [neg_mul] at h
 have h1:E* x^ A < (4*(|K| + 1))⁻¹:=by rw [hE,mul_comm]; exact h
 have h2:(|K| + 1)*(E* x^ A) < 1/4:=by
    have:=mul_lt_mul_of_pos_left h1 (by positivity:(0:ℝ) < |K| + 1)
    calc _ < (|K| + 1)*(4*(|K| + 1))⁻¹:=this
      _=1/4:=by field_simp
 have h3:K* E≤(|K| + 1)* E :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hE0.le
 rw [Real.rpow_neg qu.le,show (x^ A)⁻¹/4=(1/4)/ x^ A by field_simp,
    le_div_iff₀ hxA]
 nlinarith
lemma Ze2 {a:ℝ} (ha:0 < a) (k:ℤ):a^ k= Real.exp (Real.log a* k):=by
 rw [← Real.rpow_intCast,Real.rpow_def_of_pos ha]
theorem Zot {ε : ℝ} (qb : 0 < ε) (hε : (18 : ℝ) ^ 121 * ε ≤ 1 / 100) : Zo9 ε := by
  intro A hA P
  have hz0:0 < Real.log (101/100:ℝ):=Real.log_pos (by norm_num)
  have hy0:0 < Real.log (26/25:ℝ):=Real.log_pos (by norm_num)
  obtain ⟨C₁,hC₁⟩:=Ziu (b:=Real.log (101/100:ℝ)*(3/100)) (by positivity) 1 A
  obtain ⟨C₂,hC₂⟩:=Ziu (b:=Real.log (26/25:ℝ)*(1/100)) (by positivity)
    (28*3^ P) A
  have h18:18* ε≤1/100:=by
    have:(18:ℝ)≤18^121:=by norm_num
    nlinarith
  have h9:5* Real.log 9 < 16* Real.log 2:=by
    have:=Real.log_lt_log (by norm_num:(0:ℝ) < 9^5) (by norm_num:(9:ℝ)^5 < 2^16)
    rw [Real.log_pow,Real.log_pow] at this
    push_cast at this
    linarith
  have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
  refine ⟨max C₁ C₂,fun n hn ξ hξ m hm qr l hDB=>?_⟩
  obtain ⟨-,hB,qe8⟩:=hDB
  have qfb:=hC₁ m (le_of_max_le_left hm)
  have qew:=hC₂ m (le_of_max_le_right hm)
  set j₀:=n/2-(m+1) with hj₀
  set M:ℝ:=(m:ℝ)+1 with hM
  have qq:0 < M:=by positivity
  set L:=Zsy n ε ξ j₀ l with hL
  set s:ℤ:=Zsa n ε ξ j₀ l with hs
  have hLs:L= l+ s:=by rw [hL,hs]; unfold Zsy Zsa; ring
  have qn:(0:ℝ) < s:=lt_of_le_of_lt (div_nonneg qq.le (sq_nonneg _)) qe8
  have qbc:=Zau hn hξ qb h18 hB
  have hNj:((n/2:ℕ):ℝ)-(j₀:ℝ)= M:=by
    rw [hj₀,Nat.cast_sub qr]; push_cast; ring
  rw [hNj] at qbc
  have hsM:(s:ℝ) < 16/5* M:=by
    have:=mul_lt_mul_of_pos_left h9 qq
    by_contra hc
    push Not at hc
    nlinarith
  set q:ℝ:=M/100 with hq
  set x:ℝ:=45/2* M-7*((s:ℝ)+ q) with hx
  have hxM:3/100* M≤ x:=by rw [hx,hq]; linarith
  set c:ℝ:=Real.exp (-(Real.log (101/100:ℝ)* x)) with hc
  set D₀:ℝ:=Real.exp (-(Real.log (26/25:ℝ)* q)) with hD₀
  have qt:0≤ c:=(Real.exp_pos _).le
  have hD0:0 < D₀:=Real.exp_pos _
  have hLr:(L:ℝ)= l+ s:=by rw [hLs]; push_cast; ring
  set ind:ℕ→ ℤ→ ℝ:=fun _ l'=>if (L:ℝ)+ q < l' then 1 else 0 with qj6
  have ind_b:∀ j l',0≤ ind j l'∧ ind j l'≤1:=fun j l'=>by
    simp only [qj6]; split_ifs <;> norm_num
  have ind_le : ∀ j l', ind j l' ≤ min (D₀ * (26 / 25 : ℝ) ^ (l' - L)) 1 := by
    intro j l'
    simp only [qj6]
    split_ifs with h
    · refine le_min ?_ le_rfl
      rw [Ze2 (by norm_num),hD₀,← Real.exp_add]
      apply Real.one_le_exp
      push_cast
      nlinarith
    · exact le_min (mul_nonneg hD0.le (zpow_nonneg (by norm_num) _)) zero_le_one
  have far_le:∀ j' l',Zqs j₀ M j'≤ VT c j₀ l j' l'+ ind j' l':=by
    intro j' l'
    have hv:=Znr qt j₀ l j' l'
    have hi:=ind_b j' l'
    unfold Zqs
    split_ifs with qcr
    · by_cases hl':(L:ℝ)+ q < l'
      · have:ind j' l'=1:=if_pos hl'
        linarith
      · have hVT:VT c j₀ l j' l'=1:=by
         unfold VT
         apply min_eq_right
         rw [Ze2 (by norm_num),hc,← Real.exp_add]
         apply Real.one_le_exp
         push Not at hl'
         push_cast
         have:x≤25*((j':ℝ)- j₀)-7*((l':ℝ)- l):=by rw [hx]; linarith
         nlinarith
        linarith
    · linarith
  have bVT0:∀ j l',0≤ VT c j₀ l j l':=fun j l'=>(Znr qt j₀ l j l').1
  have bVT1:∀ j l',VT c j₀ l j l'≤1:=fun j l'=>(Znr qt j₀ l j l').2
  have bfar:=Zig (g:=fun j' _=>Zqs j₀ M j') (fun j' _=>(Zg0 _ _ _).1)
    (fun j' _=>(Zg0 _ _ _).2) P
  have bsum:=Zig (g:=fun j' l'=>VT c j₀ l j' l'+ ind j' l') (B:=2)
    (fun j' l'=>add_nonneg (bVT0 j' l') (ind_b j' l').1)
    (fun j' l'=>by linarith [bVT1 j' l',(ind_b j' l').2]) P
  have bVT:=Zig bVT0 bVT1 P
  have bind:=Zig (fun a b=>(ind_b a b).1) (fun a b=>(ind_b a b).2) P
  have qal:=Zgr (g:=fun j' _=>Zqs j₀ M j')
    (g':=fun j' l'=>VT c j₀ l j' l'+ ind j' l') (fun j' _=>(Zg0 _ _ _).1)
    (fun j' _=>(Zg0 _ _ _).2)
    (fun j' l'=>add_nonneg (bVT0 j' l') (ind_b j' l').1)
    (fun j' l'=>(by linarith [bVT1 j' l',(ind_b j' l').2]:VT c j₀ l j' l'+ ind j' l'≤2))
    far_le P
  have qg8:=Zhs bVT0 bVT1 (fun a b=>(ind_b a b).1) (fun a b=>(ind_b a b).2) P
  have hI : fpE (Zsf P (VT c j₀ l)) L j₀ l ≤ c := by
    refine (Zc3 bVT0 bVT1 bVT0 (fun _ _=>le_rfl) (Zqi qt j₀ l) P L j₀ l).trans
      ?_
    unfold VT; simp
  have hII : fpE (Zsf P ind) L j₀ l ≤ 28 * (3 ^ P * D₀) :=
    Zeh hD0 (fun a b => (ind_b a b).1) ind_le P j₀ l (by
      have:(0:ℤ) < s:=by exact_mod_cast qn
      omega)
  have h1':c≤ M^(-A)/4:=by
    refine le_trans ?_ (by simpa using qfb)
    rw [hc]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h2':28*(3^ P* D₀)≤ M^(-A)/4:=by
    refine le_trans (le_of_eq ?_) qew
    rw [hD₀,hq]; ring_nf
  calc fpE (Zsf P (fun j' _ => Zqs j₀ M j')) L j₀ l
      ≤ fpE (Zsf P (fun j' l' => VT c j₀ l j' l' + ind j' l')) L j₀ l :=
        Zn3 le_rfl (by norm_num : (1 : ℝ) ≤ 2) (fun a b => (bfar a b).1)
         (fun a b=>(bfar a b).2) (fun a b=>(bsum a b).1) (fun a b=>(bsum a b).2) qal L j₀ l
    _ = fpE (fun j' l'=>Zsf P (VT c j₀ l) j' l'+ Zsf P ind j' l') L j₀ l:=by
        congr 1; funext a b; exact qg8 a b
    _ = fpE (Zsf P (VT c j₀ l)) L j₀ l + fpE (Zsf P ind) L j₀ l :=
        Zov le_rfl le_rfl (fun a b => (bVT a b).1) (fun a b => (bVT a b).2)
         (fun a b=>(bind a b).1) (fun a b=>(bind a b).2) L j₀ l
    _≤ c+28*(3^ P* D₀):=add_le_add hI hII
    _≤ M^(-A)/4+ M^(-A)/4:=add_le_add h1' h2'
    _= M^(-A)/2:=by ring
theorem Zc2 {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (qaj:Zpm ε):TaoTheorem :=
 Zah qb qi qaj (Zot qb qi)
end TaoCollatz
end Tao_Sec7WalkTail

section Tao_LocalLimitBinom
open Finset
namespace TaoCollatz
noncomputable def bnm (t i:ℕ):ℝ:=(t.choose i:ℝ)/2^ t
lemma Zlw (t i:ℕ):0≤ bnm t i:=by unfold bnm; positivity
lemma Zj7 {t i:ℕ} (h:t < i):bnm t i=0:=by
 unfold bnm; rw [Nat.choose_eq_zero_of_lt h]; simp
lemma Zqd (t:ℕ):∑ i∈ range (t+1),bnm t i=1:=by
 unfold bnm
 rw [← Finset.sum_div,div_eq_one_iff_eq (by positivity)]
 exact_mod_cast Nat.sum_range_choose t
lemma Zl4 (t N:ℕ):∑ i∈ range N,bnm t i≤1:=by
  calc ∑ i ∈ range N, bnm t i ≤ ∑ i ∈ range (N + t + 1), bnm t i :=
        Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          (fun i _ _=>Zlw t i)
    _ = ∑ i ∈ range (t + 1), bnm t i := by
        rw [show N + t + 1 = (t + 1) + N by omega, Finset.sum_range_add,
          Finset.sum_eq_zero (s:=range N) fun i _=>Zj7 (by omega),add_zero]
    _=1:=Zqd t
lemma Zoz (t i:ℕ):bnm (t+1) (i+1)=(bnm t i+ bnm t (i+1))/2:=by
 unfold bnm
 rw [show t+1= t.succ from rfl,show i+1= i.succ from rfl,Nat.choose_succ_succ]
 push_cast; rw [pow_succ]; field_simp
lemma Zew (t:ℕ):bnm t 0=1/2^ t:=by unfold bnm; simp
lemma Zht (f:ℕ→ ℝ) (t:ℕ) :
    ∑ i∈ range (t+2),bnm (t+1) i* f i =
      (∑ i∈ range (t+1),bnm t i* f i+∑ i∈ range (t+1),bnm t i* f (i+1))/2:=by
 rw [Finset.sum_range_succ',Zew]
 simp_rw [Zoz]
 have e1:∑ i∈ range (t+1),(bnm t i+ bnm t (i+1))/2* f (i+1) =
      (∑ i∈ range (t+1),bnm t i* f (i+1)+∑ i∈ range (t+1),bnm t (i+1)* f (i+1))/2:=by
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _=>by ring
 rw [e1]
 have e2:∑ i∈ range (t+1),bnm t (i+1)* f (i+1)+ bnm t 0* f 0 =
      ∑ i∈ range (t+1),bnm t i* f i:=by
    rw [← Finset.sum_range_succ' (fun i=>bnm t i* f i),Finset.sum_range_succ,
      Zj7 (show t < t+1 by omega)]; ring
 rw [Zew] at e2
 have:(1:ℝ)/2^(t+1)=1/2^ t/2:=by rw [pow_succ]; field_simp
 rw [this,← e2]; ring
lemma Zbs (n:ℕ) :
   ((n.centralBinom:ℝ)/4^ n)^2*(2* n+1)≤1:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   have h:=Nat.succ_mul_centralBinom_succ n
   have hr:((n+1).centralBinom:ℝ)=2*(2* n+1)* n.centralBinom/(n+1):=by
      rw [eq_div_iff (by positivity)]; exact_mod_cast (by rw [mul_comm]; exact h)
   set u:ℝ:=(n.centralBinom:ℝ)/4^ n with hu
   have e:((n+1).centralBinom:ℝ)/4^(n+1)=(2* n+1)/(2*(n+1))* u:=by
      rw [hr,hu,pow_succ]; field_simp; ring
   rw [e]
   push_cast
   have hk:(2*(n:ℝ)+1)/(2*(n+1))≤1:=by
      rw [div_le_one (by positivity)]; linarith
   have hk0:0≤(2*(n:ℝ)+1)/(2*(n+1)):=by positivity
   have key:((2*(n:ℝ)+1)/(2*(n+1)))^2*(2*(n+1)+1)≤2* n+1:=by
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; nlinarith
   calc ((2*(n:ℝ)+1)/(2*(n+1))* u)^2*(2*(n+1:ℝ)+1)
       = u^2*(((2*(n:ℝ)+1)/(2*(n+1)))^2*(2*(n+1)+1)):=by ring
      _≤ u^2*(2* n+1):=mul_le_mul_of_nonneg_left key (sq_nonneg u)
      _≤1:=ih
lemma Zf5 (t:ℕ):bnm t (t/2)^2*(t+1)≤1:=by
 obtain ⟨n,rfl | rfl⟩:=Nat.even_or_odd' t
 · have h:=Zbs n
   rw [Nat.centralBinom_eq_two_mul_choose] at h
   have e:2* n/2= n:=by omega
   unfold bnm; rw [e,pow_mul]; norm_num at h ⊢; linarith
 · have h:=Zbs (n+1)
   rw [Nat.centralBinom_eq_two_mul_choose] at h
   have e:(2* n+1)/2= n:=by omega
   have hc:(2*(n+1)).choose (n+1)=2*(2* n+1).choose n:=by
      rw [show 2*(n+1)=2* n+1+1 by ring,Nat.choose_succ_succ (2* n+1) n,
       Nat.choose_symm_half]; ring
   rw [hc] at h
   unfold bnm; rw [e]
   have e4:(4:ℝ)^(n+1)=2*2^(2* n+1):=by
      rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]; rw [← pow_succ']; ring_nf
   rw [e4] at h; push_cast at h ⊢
   have:(2*((2* n+1).choose n:ℝ))/(2*2^(2* n+1)) =
       ((2* n+1).choose n:ℝ)/2^(2* n+1):=by field_simp
   rw [this] at h
   have hx:=sq_nonneg (((2* n+1).choose n:ℝ)/2^(2* n+1))
   nlinarith
lemma Zmb (t i:ℕ):bnm t i≤ bnm t (t/2):=by
 unfold bnm
 gcongr
 exact_mod_cast Nat.choose_le_middle i t
lemma Zgs (t i:ℕ):bnm t i^2*(t+1)≤1:=by
 have h1:=Zmb t i
 have h0:=Zlw t i
 have:=Zf5 t
 have:bnm t i^2≤ bnm t (t/2)^2:=pow_le_pow_left₀ h0 h1 2
 nlinarith [show (0:ℝ)≤ t+1 by positivity]
lemma Zed (t i:ℕ):bnm t i≤1/ Real.sqrt (t+1):=by
 have hs:0 < Real.sqrt (t+1):=Real.sqrt_pos.mpr (by positivity)
 rw [le_div_iff₀ hs]
 have h:=Zgs t i
 have h0:=Zlw t i
 have hsq:Real.sqrt (t+1)^2= t+1:=Real.sq_sqrt (by positivity)
 nlinarith [sq_nonneg (bnm t i* Real.sqrt (t+1)-1),mul_nonneg h0 hs.le]
lemma Zkd {t i:ℕ} (h:t/2≤ i):bnm t (i+1)≤ bnm t i:=by
 unfold bnm
 gcongr
 have e:=Nat.choose_succ_right_eq t i
 have:t- i≤ i+1:=by omega
 have:t.choose (i+1)*(i+1)≤ t.choose i*(i+1):=by
  rw [e]; exact Nat.mul_le_mul_left _ this
 exact_mod_cast Nat.le_of_mul_le_mul_right this (by omega)
lemma Zor {t i j:ℕ} (hi:t/2≤ i) (hij:i≤ j):bnm t j≤ bnm t i:=by
 induction j,hij using Nat.le_induction with
 | base=>exact le_rfl
 | succ j hj ih=>exact (Zkd (le_trans hi hj)).trans ih
lemma Zad {f : ℕ → ℝ} {m K w : ℕ} (hK : 1 ≤ K) (qy : ∀ i, 0 ≤ f i)
    (qcj:∀ i j,m≤ i→ i≤ j→ f j≤ f i) (qg:∀ n,∑ i∈ Ico m n,f i≤1)
    (P:ℕ→ Prop) [DecidablePred P] (qav:∀ a,((Ico a (a+ K)).filter P).card≤ w)
    (n:ℕ):∑ i∈ Ico m n,(if P i then f i else 0)≤ w*(f m+1/ K):=by
  have qz:(0:ℝ) < K:=by exact_mod_cast hK
  have block : ∀ a, m ≤ a → ∑ i ∈ Ico a (a + K), (if P i then f i else 0) ≤ w * f a := by
    intro a ha
    rw [← Finset.sum_filter]
    calc ∑ i ∈ (Ico a (a + K)).filter P, f i ≤ ∑ i ∈ (Ico a (a + K)).filter P, f a :=
          Finset.sum_le_sum fun i hi=>by
            simp only [Finset.mem_filter,Finset.mem_Ico] at hi
            exact qcj a i ha hi.1.1
      _=((Ico a (a+ K)).filter P).card* f a:=by rw [Finset.sum_const,nsmul_eq_mul]
      _≤ w* f a:=mul_le_mul_of_nonneg_right (by exact_mod_cast qav a) (qy a)
  have avg : ∀ a, m ≤ a → K * f (a + K) ≤ ∑ i ∈ Ico a (a + K), f i := by
    intro a ha
    calc (K : ℝ) * f (a + K) = ∑ i ∈ Ico a (a + K), f (a + K) := by
          rw [Finset.sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]
      _ ≤ ∑ i ∈ Ico a (a + K), f i := Finset.sum_le_sum fun i hi => by
          simp only [Finset.mem_Ico] at hi
          exact qcj i (a+ K) (by omega) hi.2.le
  have ind:∀ R:ℕ,∑ i∈ Ico m (m+(R+1)* K),(if P i then f i else 0) ≤
      w* f m+ w/ K*∑ i∈ Ico m (m+ R* K),f i:=by
    intro R
    induction R with
    | zero=>simpa using block m le_rfl
    | succ R ih =>
      have s1:=Finset.sum_Ico_consecutive (fun i=>if P i then f i else 0)
        (show m≤ m+(R+1)* K by omega)
        (show m+(R+1)* K≤ m+(R+1+1)* K by nlinarith)
      have s2:=Finset.sum_Ico_consecutive f (show m≤ m+ R* K by omega)
        (show m+ R* K≤ m+(R+1)* K by nlinarith)
      rw [← s1,← s2]
      have hb:=block (m+(R+1)* K) (by omega)
      rw [show m+(R+1)* K+ K= m+(R+1+1)* K by ring] at hb
      have ha:=avg (m+ R* K) (by omega)
      rw [show m+ R* K+ K= m+(R+1)* K by ring] at ha
      have hw0:(0:ℝ)≤ w:=by positivity
      have:(w:ℝ)* f (m+(R+1)* K)≤ w/ K*∑ i∈ Ico (m+ R* K) (m+(R+1)* K),f i:=by
        rw [div_mul_eq_mul_div,le_div_iff₀ qz]; nlinarith
      linarith
  have q8:Ico m n⊆ Ico m (m+(n+1)* K):=by
    intro i hi; simp only [Finset.mem_Ico] at hi ⊢; constructor <;> nlinarith
  calc ∑ i ∈ Ico m n, (if P i then f i else 0)
      ≤ ∑ i ∈ Ico m (m + (n + 1) * K), (if P i then f i else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg q8 (fun i _ _=>by split_ifs <;> simp [qy])
    _≤ w* f m+ w/ K*∑ i∈ Ico m (m+ n* K),f i:=ind n
    _ ≤ w * f m + w / K * 1 := by
        gcongr; exact qg _
    _= w*(f m+1/ K):=by ring
theorem Zld (t K w : ℕ) (hK : 1 ≤ K) (P : ℕ → Prop) [DecidablePred P]
    (qav:∀ a,((Ico a (a+ K)).filter P).card≤ w) :
    ∑ i ∈ range (t + 1), (if P i then bnm t i else 0) ≤
      2* w*(1/ Real.sqrt (t+1)+1/ K):=by
  set μ:=1/ Real.sqrt (t+1)
  have qg : ∀ n, ∑ i ∈ Ico (t / 2) n, bnm t i ≤ 1 := fun n =>
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi=>by simp only [Finset.mem_Ico,Finset.mem_range] at hi ⊢; omega)
      (fun i _ _=>Zlw t i)).trans (Zl4 t n)
  have qcj:∀ i j,t/2≤ i→ i≤ j→ bnm t j≤ bnm t i:=fun i j hi hij=>Zor hi hij
  have hR:∑ i∈ Ico (t/2) (t+1),(if P i then bnm t i else 0)≤ w*(μ+1/ K):=by
    refine (Zad hK (Zlw t) qcj qg P qav _).trans ?_
    gcongr; exact Zed _ _
  set Q:ℕ→ Prop:=fun i=>i≤ t∧ P (t- i) with hQ
  have qld : ∀ a, ((Ico a (a + K)).filter Q).card ≤ w := by
    intro a
    refine le_trans ?_ (qav (t+1-(a+ K)))
    refine Finset.card_le_card_of_injOn (fun i=>t- i) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter,Finset.mem_Ico,Set.mem_ofPred_eq,hQ] at hi
      simp only [Finset.coe_filter,Finset.mem_Ico,Set.mem_ofPred_eq]
      refine ⟨⟨by omega,by omega⟩,hi.2.2⟩
    · intro i hi j hj hij
      simp only [Finset.coe_filter,Finset.mem_Ico,Set.mem_ofPred_eq,hQ] at hi hj
      simp only at hij; omega
  have hL : ∑ i ∈ range (t / 2), (if P i then bnm t i else 0) ≤ w * (μ + 1 / K) := by
    have e1 : ∑ i ∈ range (t / 2), (if P i then bnm t i else 0) ≤
        ∑ i∈ range (t+1),(if i < t/2∧ P i then bnm t i else 0):=by
      rw [← Finset.sum_range_add_sum_Ico _ (show t/2≤ t+1 by omega)]
      have : ∑ i ∈ range (t / 2), (if P i then bnm t i else 0) =
          ∑ i∈ range (t/2),(if i < t/2∧ P i then bnm t i else 0) :=
        Finset.sum_congr rfl fun i hi=>by
          simp only [Finset.mem_range] at hi; simp [hi]
      rw [this]
      have:0≤∑ i∈ Ico (t/2) (t+1),(if i < t/2∧ P i then bnm t i else 0) :=
        Finset.sum_nonneg fun i _=>by split_ifs <;> simp [Zlw]
      linarith
    have e2 : ∑ i ∈ range (t + 1), (if i < t / 2 ∧ P i then bnm t i else 0) =
        ∑ i∈ range (t+1),(if t- i < t/2∧ P (t- i) then bnm t i else 0):=by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi=>?_
      simp only [Finset.mem_range] at hi
      rw [show t+1-1- i= t- i by omega]
      have:bnm t (t- i)= bnm t i:=by unfold bnm; rw [Nat.choose_symm (by omega)]
      rw [this]
    have e3 : ∑ i ∈ range (t + 1), (if t - i < t / 2 ∧ P (t - i) then bnm t i else 0) ≤
        ∑ i∈ Ico (t/2) (t+1),(if Q i then bnm t i else 0):=by
      rw [← Finset.sum_range_add_sum_Ico _ (show t/2≤ t+1 by omega)]
      have : ∑ i ∈ range (t / 2), (if t - i < t / 2 ∧ P (t - i) then bnm t i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi=>by
          simp only [Finset.mem_range] at hi; rw [if_neg (by omega)]
      rw [this,zero_add]
      refine Finset.sum_le_sum fun i hi=>?_
      simp only [Finset.mem_Ico] at hi
      by_cases h:t- i < t/2∧ P (t- i)
      · rw [if_pos h,if_pos ⟨by omega,h.2⟩]
      · rw [if_neg h]; split_ifs <;> simp [Zlw]
    refine (e1.trans (e2 ▸ e3)).trans ?_
    refine (Zad hK (Zlw t) qcj qg Q qld _).trans ?_
    gcongr; exact Zed _ _
  rw [← Finset.sum_range_add_sum_Ico _ (show t/2≤ t+1 by omega)]
  linarith
end TaoCollatz
end Tao_LocalLimitBinom

section Tao_Sec7Lemma710Hit
open Finset
namespace TaoCollatz
theorem Zb0 {g V : ℕ → ℤ → ℝ} (qa : ∀ j l, 0 ≤ g j l) (hg1 : ∀ j l, g j l ≤ 1)
   (hV0:∀ j l,0≤ V j l) (hV1:∀ j l,V j l≤1)
   (hS : ∀ j l, ∃ S, HasSum (fun c : ℕ => Zp4 c *
     max (g (j+1) (l+((c+2:ℕ):ℤ))) (V (j+1) (l+((c+2:ℕ):ℤ)))) S∧ S≤ V j l) :
   ∀ (p:ℕ) (L:ℤ) (j:ℕ) (l:ℤ),fpE (Zsf p g) L j l≤ V j l:=by
 set W:ℕ→ ℤ→ ℝ:=fun j l=>max (g j l) (V j l) with hW
 have hW0:∀ j l,0≤ W j l:=fun j l=>le_max_of_le_right (hV0 j l)
 have hW1:∀ j l,W j l≤1:=fun j l=>max_le (hg1 j l) (hV1 j l)
 have hVW:∀ j l,V j l≤ W j l:=fun j l=>le_max_right _ _
 have e3:∀ (j:ℕ) (l:ℤ),W (j+1) (l+((1+2:ℕ):ℤ))= W (j+1) (l+3):=by
   intro j l; norm_num
 have key : ∀ k : ℕ, ∀ j l, Zr8 W j l - V j l ≤ (3 / 4) ^ k := by
   intro k
   induction k with
   | zero =>
     intro j l
     have:=Zpa hW0 hW1 j l
     have:=hV0 j l
     simp only [pow_zero]; linarith
   | succ k ih =>
     intro j l
     obtain ⟨S,hS1,hS2⟩:=hS j l
     have hw : HasSum (fun c => wP c * W (j + 1) (l + ((c + 2 : ℕ) : ℤ)))
         (S-1/4* W (j+1) (l+((1+2:ℕ):ℤ))):=Zg7 hS1
     rw [e3] at hw
     rw [Zl5 hW0 hW1 j l]
     have hsT:=Zeq (fun c=>Zis hW0 hW1 (j+1) (l+((c+2:ℕ):ℤ)))
        (fun c=>Zpa hW0 hW1 (j+1) (l+((c+2:ℕ):ℤ)))
     have hT : HasSum (fun c => wP c * Zr8 W (j + 1) (l + ((c + 2 : ℕ) : ℤ)))
         (∑' c:ℕ,(if c=1 then 0 else Zp4 c)* Zr8 W (j+1) (l+((c+2:ℕ):ℤ))) :=
        hsT.hasSum
     have hd:=hT.sub hw
     have qh := hasSum_le (fun c=>by
         show wP c * Zr8 W (j + 1) (l + ((c + 2 : ℕ) : ℤ)) -
             wP c* W (j+1) (l+((c+2:ℕ):ℤ))≤ wP c*(3/4)^ k
         rw [← mul_sub]
         refine mul_le_mul_of_nonneg_left ?_ (Zn4 c)
         have:=ih (j+1) (l+((c+2:ℕ):ℤ))
         have:=hVW (j+1) (l+((c+2:ℕ):ℤ))
         linarith) hd (Zmw.mul_right ((3/4)^ k))
     rw [pow_succ]
     linarith
 have hA:∀ j l,Zr8 W j l≤ V j l:=by
   intro j l
   by_contra hcon
   push Not at hcon
   obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one (sub_pos.mpr hcon) (show (3/4:ℝ) < 1 by norm_num)
   have:=key k j l
   linarith
 have hB : ∀ p j l, Zsf p g j l ≤ W j l := by
   intro p
   induction p with
   | zero=>intro j l; exact le_max_left _ _
   | succ p ih =>
     intro j l
     have hb:=Zig qa hg1 p
     show Zr8 (Zsf p g) j l≤ W j l
     exact (Zlu (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) hW0 hW1 ih j l).trans
        ((hA j l).trans (hVW j l))
 intro p L
 have hb:=Zig qa hg1 p
 refine Zdk le_rfl (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) hV0 hV1 ?_
 intro j l
 obtain ⟨S,hS1,hS2⟩:=hS j l
 have hw : HasSum (fun c => wP c * W (j + 1) (l + ((c + 2 : ℕ) : ℤ)))
     (S-1/4* W (j+1) (l+((1+2:ℕ):ℤ))):=Zg7 hS1
 rw [e3] at hw
 have hsV:=Zeq (fun c=>hV0 (j+1) (l+((c+2:ℕ):ℤ)))
   (fun c=>hV1 (j+1) (l+((c+2:ℕ):ℤ)))
 refine ⟨hsV,?_⟩
 have h1:∑' c:ℕ,wP c* V (j+1) (l+((c+2:ℕ):ℤ))≤ S-1/4* W (j+1) (l+3) :=
   hasSum_le (fun c=>mul_le_mul_of_nonneg_left (hVW _ _) (Zn4 c)) hsV.hasSum hw
 have h2 : (if L < l + 3 then Zsf p g (j + 1) (l + 3) else V (j + 1) (l + 3)) ≤
     W (j+1) (l+3):=by
   split_ifs
   · exact hB p _ _
   · exact hVW _ _
 linarith
section phi
variable (h:ℕ→ ℝ)
noncomputable def Zsk (t j:ℕ):ℝ:=∑ i∈ range (t+1),bnm t i* h (j+ i/2+1)
noncomputable def Zsx (t j:ℕ):ℝ:=∑ i∈ range (t+1),bnm t i* h (j+(i+1)/2+1)
lemma Znh (j:ℕ):Zsk h 0 j= h (j+1):=by simp [Zsk,bnm]
lemma Zob (j:ℕ):Zsx h 0 j= h (j+1):=by simp [Zsx,bnm]
lemma Znl (t j:ℕ):Zsk h (t+1) j=(Zsk h t j+ Zsx h t j)/2:=by
 unfold Zsk Zsx
 rw [Zht (fun i=>h (j+ i/2+1)) t]
lemma Zoh (t j:ℕ):Zsx h (t+1) j=(Zsx h t j+ Zsk h t (j+1))/2:=by
 unfold Zsk Zsx
 rw [Zht (fun i=>h (j+(i+1)/2+1)) t]
 congr 2
 refine Finset.sum_congr rfl fun i _=>?_
 congr 2; omega
lemma Zp7:∀ t j,Zsx h t j =
     ∑ c∈ range t,Zsk h (t-1- c) (j+1)/2^(c+1)+ h (j+1)/2^ t
   | 0,j=>by simp [Zob]
   | t+1,j=>by
     rw [Zoh,Zp7 t j,Finset.sum_range_succ']
     have e:∀ c∈ range t,Zsk h (t+1-1-(c+1)) (j+1)/2^(c+1+1) =
       Zsk h (t-1- c) (j+1)/2^(c+1)/2:=by
      intro c _
      rw [show t+1-1-(c+1)= t-1- c by omega,pow_succ]; field_simp
     rw [Finset.sum_congr rfl e,← Finset.sum_div,show t+1-1-0= t by omega,pow_succ]
     field_simp
     ring
lemma Zl6 (c:ℕ):Zp4 c=((c:ℝ)+1)/2^(c+2):=by
 unfold Zp4; rw [one_div_pow]; ring
lemma Zqq : ∀ t j, Zsk h t j =
    ∑ c∈ range (t-1),Zp4 c* Zsk h (t-2- c) (j+1)+((t:ℝ)+1)/2^ t* h (j+1)
  | 0,j=>by simp [Znh]
  | t + 1, j => by
    rw [Znl,Zqq t j,Zp7]
    have shift : ∑ c ∈ range (t - 1), Zp4 c * Zsk h (t - 2 - c) (j + 1) =
        ∑ c∈ range t,(c:ℝ)* Zsk h (t-1- c) (j+1)/2^(c+1):=by
      rcases t with _ | t
      · simp
      · rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero,zero_mul,zero_div,add_zero]
        refine Finset.sum_congr (by simp) fun c _=>?_
        rw [Zl6,show t+1-2- c= t+1-1-(c+1) by omega]
        push_cast; ring
    rw [shift,show t+1-1= t by omega]
    have e : ∀ c ∈ range t, Zp4 c * Zsk h (t + 1 - 2 - c) (j + 1) =
        ((c : ℝ) * Zsk h (t - 1 - c) (j + 1) / 2 ^ (c + 1) +
          Zsk h (t-1- c) (j+1)/2^(c+1))/2:=by
      intro c _
      rw [Zl6,show t+1-2- c= t-1- c by omega,pow_succ _ (c+1)]
      field_simp
    rw [Finset.sum_congr rfl e,← Finset.sum_div,Finset.sum_add_distrib]
    push_cast
    rw [pow_succ]
    field_simp
    ring
lemma Zc0 (n:ℕ) :
   ∑ c∈ range n,Zp4 c=1-((n:ℝ)+2)/2^(n+1):=by
 induction n with
 | zero=>norm_num
 | succ n ih =>
   rw [Finset.sum_range_succ,ih,Zl6]
   push_cast; rw [pow_succ _ (n+1)]; field_simp; ring
lemma Zca (t j:ℕ) :
    HasSum (fun c:ℕ=>Zp4 c *
      (if t < c+2 then h (j+1) else Zsk h (t-(c+2)) (j+1))) (Zsk h t j):=by
  set n:=t-1
  have hF:∀ c,Zp4 c*(if t < c+2 then h (j+1) else Zsk h (t-(c+2)) (j+1)) =
      Zp4 c* h (j+1)+(if c∈ range n then
        Zp4 c*(Zsk h (t-2- c) (j+1)- h (j+1)) else 0):=by
    intro c
    by_cases hc:c < n
    · rw [if_neg (by omega),if_pos (Finset.mem_range.mpr hc),
        show t-(c+2)= t-2- c by omega]; ring
    · rw [if_pos (by omega),if_neg (by simpa using hc)]; ring
  have h1:=(Zfr.mul_right (h (j+1))).add
    (hasSum_sum_of_ne_finset_zero (s:=range n)
      (f:=fun c=>if c∈ range n then Zp4 c*(Zsk h (t-2- c) (j+1)- h (j+1))
        else 0) (fun c hc=>if_neg hc))
  refine Zhw h1 (fun c=>(hF c).symm) ?_
  rw [Zqq h t j,Finset.sum_congr rfl (fun c hc=>if_pos hc),Finset.sum_congr rfl
    (fun c _=>mul_sub (Zp4 c) _ _),Finset.sum_sub_distrib,← Finset.sum_mul,
    Zc0]
  have:((n:ℝ)+2)/2^(n+1)=((t:ℝ)+1)/2^ t:=by
    rcases t with _ | t
    · simp [n]
    · simp only [n,Nat.add_sub_cancel]; push_cast; ring_nf
  rw [this]; ring
lemma Zj9 (h0:∀ j,0≤ h j) (h1:∀ j,h j≤1) (t j:ℕ) :
  0≤ Zsk h t j∧ Zsk h t j≤1:=by
 unfold Zsk
 refine ⟨Finset.sum_nonneg fun i _=>mul_nonneg (Zlw _ _) (h0 _),?_⟩
 calc ∑ i∈ range (t+1),bnm t i* h (j+ i/2+1)≤∑ i∈ range (t+1),bnm t i :=
       Finset.sum_le_sum fun i _=>mul_le_of_le_one_right (Zlw _ _) (h1 _)
  _=1:=Zqd t
end phi
section hit
open Classical
def Zrr (A:Set ℕ) (L:ℤ) (R:ℕ) (j:ℕ) (l:ℤ):Prop :=
 ∃ a∈ A,j < a∧ l+2*((a:ℤ)- j)≤ L+ R
def Zr1 (A:Set ℕ) (R:ℕ) (j:ℕ):Prop:=∃ a∈ A,j≤ a∧2*((a:ℤ)- j)≤ R
noncomputable def Zsu (A:Set ℕ) (L:ℤ) (R:ℕ) (j:ℕ) (l:ℤ):ℝ :=
 if L < l then (if Zrr A L R j l then 1 else 0)
 else Zsk (fun j'=>if Zr1 A R j' then 1 else 0) (L- l).toNat j
lemma Zi8 (A:Set ℕ) (L:ℤ) (R:ℕ) (j:ℕ) (l:ℤ) :
  0≤ Zsu A L R j l∧ Zsu A L R j l≤1:=by
 unfold Zsu
 split_ifs
 · norm_num
 · norm_num
 · exact Zj9 _ (fun _=>by split_ifs <;> norm_num) (fun _=>by split_ifs <;> norm_num) _ _
theorem Zn9 {g:ℕ→ ℤ→ ℝ} (qa:∀ j l,0≤ g j l) (hg1:∀ j l,g j l≤1)
    {A:Set ℕ} {L:ℤ} {R:ℕ} (hgA:∀ j l,0 < g j l→ j∈ A∧ L < l∧ l≤ L+ R)
    {K w:ℕ} (hK:1≤ K) (qav:∀ x,((Ico x (x+ K)).filter (Zr1 A R)).card≤ w)
    (p j₀:ℕ) (l₀:ℤ) (hl:l₀≤ L) :
    fpE (Zsf p g) L j₀ l₀ ≤
      4* w*(1/ Real.sqrt (((L- l₀).toNat:ℕ)+1)+1/ K):=by
  set hA:ℕ→ ℝ:=fun j'=>if Zr1 A R j' then 1 else 0 with hhA
  have qff : ∀ j l, g j l ≤ if j ∈ A ∧ L < l ∧ l ≤ L + R then 1 else 0 := by
    intro j l
    split_ifs with h
    · exact hg1 j l
    · rcases (qa j l).lt_or_eq with h' | h'
      · exact absurd (hgA j l h') h
      · exact h'.symm.le
  have qgx : ∀ j l, ∃ S, HasSum (fun c : ℕ => Zp4 c *
      max (g (j+1) (l+((c+2:ℕ):ℤ))) (Zsu A L R (j+1) (l+((c+2:ℕ):ℤ)))) S ∧
      S≤ Zsu A L R j l:=by
    intro j l
    have qg : Summable (fun c : ℕ => Zp4 c *
        max (g (j+1) (l+((c+2:ℕ):ℤ))) (Zsu A L R (j+1) (l+((c+2:ℕ):ℤ)))) :=
      Summable.of_nonneg_of_le
        (fun c=>mul_nonneg (Zfi c) (le_max_of_le_right (Zi8 _ _ _ _ _).1))
        (fun c=>mul_le_of_le_one_right (Zfi c)
          (max_le (hg1 _ _) (Zi8 _ _ _ _ _).2)) Zfr.summable
    refine ⟨_,qg.hasSum,?_⟩
    by_cases hlL:L < l
    ·
      have qb2:Zsu A L R j l= if Zrr A L R j l then 1 else 0:=by
        unfold Zsu; rw [if_pos hlL]
      have qbb:∀ c:ℕ,max (g (j+1) (l+((c+2:ℕ):ℤ)))
          (Zsu A L R (j+1) (l+((c+2:ℕ):ℤ)))≤ Zsu A L R j l:=by
        intro c
        rw [qb2]
        set l':=l+((c+2:ℕ):ℤ)
        have hl':L < l':=by simp only [l']; push_cast; omega
        refine max_le ((qff _ _).trans ?_) ?_
        · split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            refine ⟨j+1,h1.1,by omega,?_⟩
            have:=h1.2.2; simp only [l'] at this; push_cast at this ⊢; omega
          · norm_num
          · exact le_rfl
        · unfold Zsu; rw [if_pos hl']
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            obtain ⟨a,haA,ha1,ha2⟩:=h1
            refine ⟨a,haA,by omega,?_⟩
            simp only [l'] at ha2; push_cast at ha2 ⊢; omega
          · norm_num
          · exact le_rfl
      have h2:=hasSum_le (fun c=>mul_le_mul_of_nonneg_left (qbb c) (Zfi c))
        qg.hasSum (Zfr.mul_right (Zsu A L R j l))
      linarith
    ·
      push Not at hlL
      set t:=(L- l).toNat with ht
      have qb2:Zsu A L R j l= Zsk hA t j:=by unfold Zsu; rw [if_neg (by omega)]
      rw [qb2]
      refine hasSum_le (fun c=>mul_le_mul_of_nonneg_left ?_ (Zfi c)) qg.hasSum
        (Zca hA t j)
      set l':=l+((c+2:ℕ):ℤ)
      by_cases htc:t < c+2
      · rw [if_pos htc]
        have hl':L < l':=by simp only [l']; push_cast; omega
        refine max_le ((qff _ _).trans ?_) ?_
        · simp only [hhA]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; exact ⟨j+1,h1.1,le_rfl,by simp⟩
          · norm_num
          · exact le_rfl
        · unfold Zsu; rw [if_pos hl']; simp only [hhA]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            obtain ⟨a,haA,ha1,ha2⟩:=h1
            refine ⟨a,haA,by omega,?_⟩
            simp only [l'] at ha2; push_cast at ha2; omega
          · norm_num
          · exact le_rfl
      · rw [if_neg htc]
        have hl':¬ L < l':=by simp only [l']; push_cast; omega
        have hg':g (j+1) l'=0:=by
          have:=qff (j+1) l'
          rw [if_neg (fun h=>hl' h.2.1)] at this
          exact le_antisymm this (qa _ _)
        rw [hg', show Zsu A L R (j + 1) l' = Zsk hA (t - (c + 2)) (j + 1) by
          unfold Zsu; rw [if_neg hl']; congr 1; simp only [l',t]; push_cast; omega]
        exact max_le (Zj9 _ (fun _=>by simp only [hhA]; split_ifs <;> norm_num)
          (fun _=>by simp only [hhA]; split_ifs <;> norm_num) _ _).1 le_rfl
  have qbf:=Zb0 qa hg1 (fun j l=>(Zi8 A L R j l).1)
    (fun j l=>(Zi8 A L R j l).2) qgx p L j₀ l₀
  have qb2:Zsu A L R j₀ l₀= Zsk hA (L- l₀).toNat j₀:=by
    unfold Zsu; rw [if_neg (by omega)]
  rw [qb2] at qbf
  refine qbf.trans ?_
  set t:=(L- l₀).toNat
  set P:ℕ→ Prop:=fun i=>Zr1 A R (j₀+ i/2+1) with hP
  have e:Zsk hA t j₀=∑ i∈ range (t+1),(if P i then bnm t i else 0):=by
    unfold Zsk
    refine Finset.sum_congr rfl fun i _=>?_
    simp only [hhA,hP]; split_ifs <;> ring
  rw [e]
  have qlf:∀ a,((Ico a (a+(2* K-1))).filter P).card≤2* w:=by
    intro a
    set s:=(Ico a (a+(2* K-1))).filter P
    have h1 := Finset.card_le_mul_card_image (f := fun i => j₀ + i / 2 + 1) s 2 (by
      intro b _
      refine le_trans (Finset.card_le_card (t:={2*(b- j₀-1),2*(b- j₀-1)+1}) ?_)
        (Finset.card_le_two)
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega)
    have h2 : (s.image (fun i => j₀ + i / 2 + 1)) ⊆
        (Ico (j₀+ a/2+1) (j₀+ a/2+1+ K)).filter (Zr1 A R):=by
      intro x hx
      simp only [Finset.mem_image,s,Finset.mem_filter,Finset.mem_Ico,hP] at hx
      obtain ⟨i,⟨⟨hi1,hi2⟩,hiP⟩,rfl⟩:=hx
      simp only [Finset.mem_filter,Finset.mem_Ico]
      exact ⟨⟨by omega,by omega⟩,hiP⟩
    have h3:=(Finset.card_le_card h2).trans (qav _)
    omega
  have hK2:1≤2* K-1:=by omega
  have qz:(1:ℝ)≤ K:=by exact_mod_cast hK
  have hk:(1:ℝ)/((2* K-1:ℕ):ℝ)≤1/ K:=by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  refine (Zld t (2* K-1) (2* w) hK2 P qlf).trans ?_
  calc 2 * ((2 * w : ℕ) : ℝ) * (1 / Real.sqrt (t + 1) + 1 / ((2 * K - 1 : ℕ) : ℝ))
      ≤ 2*((2* w:ℕ):ℝ)*(1/ Real.sqrt (t+1)+1/ K):=by gcongr
    _= _:=by push_cast; ring
end hit
end TaoCollatz
end Tao_Sec7Lemma710Hit

section Tao_Sec7Lemma710Tail
open Finset
namespace TaoCollatz
theorem Zcn {g U : ℕ → ℤ → ℝ} {B B' : ℝ} (qa : ∀ j l, 0 ≤ g j l)
   (qc:∀ j l,g j l≤ B) (hU0:∀ j l,0≤ U j l) (hUB:∀ j l,U j l≤ B')
   (hS : ∀ j l, 1 / 4 * g (j + 1) (l + 3) +
     ∑' c:ℕ,wP c* U (j+1) (l+((c+2:ℕ):ℤ))≤ U j l) :
   ∀ j l,Zr8 g j l≤ U j l:=by
 have qx:0≤ B:=(qa 0 0).trans (qc 0 0)
 have key : ∀ k : ℕ, ∀ j l, Zr8 g j l - U j l ≤ (3 / 4) ^ k * B := by
   intro k
   induction k with
   | zero =>
     intro j l
     have:=Zpa qa qc j l
     have:=hU0 j l
     simp only [pow_zero,one_mul]; linarith
   | succ k ih =>
     intro j l
     rw [Zl5 qa qc j l]
     have hsT:=Zeq (fun c=>Zis qa qc (j+1) (l+((c+2:ℕ):ℤ)))
        (fun c=>Zpa qa qc (j+1) (l+((c+2:ℕ):ℤ)))
     have hsU:=Zeq (fun c=>hU0 (j+1) (l+((c+2:ℕ):ℤ)))
        (fun c=>hUB (j+1) (l+((c+2:ℕ):ℤ)))
     have hT : HasSum (fun c => wP c * Zr8 g (j + 1) (l + ((c + 2 : ℕ) : ℤ)))
         (∑' c:ℕ,(if c=1 then 0 else Zp4 c)* Zr8 g (j+1) (l+((c+2:ℕ):ℤ))) :=
        hsT.hasSum
     have hd:=hT.sub hsU.hasSum
     have qh := hasSum_le (fun c=>by
         show wP c * Zr8 g (j + 1) (l + ((c + 2 : ℕ) : ℤ)) -
             wP c* U (j+1) (l+((c+2:ℕ):ℤ))≤ wP c*((3/4)^ k* B)
         rw [← mul_sub]
         exact mul_le_mul_of_nonneg_left (ih _ _) (Zn4 c)) hd
        (Zmw.mul_right ((3/4)^ k* B))
     have:=hS j l
     rw [pow_succ]
     linarith
 intro j l
 by_contra hcon
 push Not at hcon
 rcases qx.lt_or_eq with hBp | hBz
 · obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hcon) hBp)
     (show (3/4:ℝ) < 1 by norm_num)
   have:=key k j l
   rw [lt_div_iff₀ hBp] at hk
   linarith
 · have:=key 0 j l
   rw [← hBz] at this; simp at this; linarith
noncomputable def ewT (c:ℝ) (L₀:ℤ) (_j:ℕ) (l:ℤ):ℝ:=min 1 (c*(26/25:ℝ)^(l- L₀))
lemma Zk2 {c:ℝ} (hc:0≤ c) (L₀:ℤ) (j:ℕ) (l:ℤ) :
  0≤ ewT c L₀ j l∧ ewT c L₀ j l≤1 :=
 ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩
lemma Zmo {c : ℝ} (hc : 0 ≤ c) (L₀ : ℤ) (j : ℕ) (l : ℤ) :
    Zr8 (ewT c L₀) j l≤ ewT (3* c) L₀ j l:=by
  set z:ℝ:=26/25 with hz
  have hz0:0 < z:=by norm_num [z]
  set U:ℕ→ ℤ→ ℝ:=fun _ l=>min 3 (3* c* z^(l- L₀)) with hU
  have hU0:∀ j l,0≤ U j l:=fun _ _=>le_min (by norm_num) (by positivity)
  have hUB:∀ j l,U j l≤3:=fun _ _=>min_le_left _ _
  have hpp:=Zcv (z:=z) hz0.le (by norm_num [z])
  have hwz:=Zg7 hpp
  have qgx : ∀ j l, 1 / 4 * ewT c L₀ (j + 1) (l + 3) +
      ∑' c':ℕ,wP c'* U (j+1) (l+((c'+2:ℕ):ℤ))≤ U j l:=by
    intro j l
    have hsU:=Zeq (fun c'=>hU0 (j+1) (l+((c'+2:ℕ):ℤ)))
      (fun c'=>hUB (j+1) (l+((c'+2:ℕ):ℤ)))
    refine le_min ?_ ?_
    · have h1 : ∑' c' : ℕ, wP c' * U (j + 1) (l + ((c' + 2 : ℕ) : ℤ)) ≤ 3 / 4 * 3 :=
        hasSum_le (fun c'=>mul_le_mul_of_nonneg_left (hUB (j+1) _) (Zn4 c')) hsU.hasSum
          (Zmw.mul_right 3)
      have h2:=(Zk2 hc L₀ (j+1) (l+3)).2
      linarith
    · set y := z ^ (l - L₀) with hy
      have hy0:0 < y:=by positivity
      have qbb:∀ c':ℕ,z^(l+((c'+2:ℕ):ℤ)- L₀)= y* z^(c'+2):=by
        intro c'
        rw [hy,← zpow_natCast,← zpow_add₀ hz0.ne']; congr 1; ring
      have h1 : ∑' c' : ℕ, wP c' * U (j + 1) (l + ((c' + 2 : ℕ) : ℤ)) ≤
          3* c* y*((z/(2- z))^2-1/4* z^(1+2)):=by
        refine hasSum_le (fun c'=>?_) hsU.hasSum (hwz.mul_left (3* c* y))
        show wP c'* U (j+1) (l+((c'+2:ℕ):ℤ))≤3* c* y*(wP c'* z^(c'+2))
        have:U (j+1) (l+((c'+2:ℕ):ℤ))≤3* c*(y* z^(c'+2)):=by
          simp only [hU]; rw [qbb]; exact min_le_right _ _
        calc wP c' * U (j + 1) (l + ((c' + 2 : ℕ) : ℤ)) ≤ wP c' * (3 * c * (y * z ^ (c' + 2))) :=
              mul_le_mul_of_nonneg_left this (Zn4 c')
          _= _:=by ring
      have h2:ewT c L₀ (j+1) (l+3)≤ c* y* z^3:=by
        refine (min_le_right _ _).trans (le_of_eq ?_)
        rw [hy,mul_assoc,← zpow_natCast,← zpow_add₀ hz0.ne']; congr 2; push_cast; ring
      have qds:z^3/4+3*((z/(2- z))^2-1/4* z^(1+2))≤3:=by
        norm_num [z]
      have hcy:0≤ c* y:=by positivity
      show 1/4* ewT c L₀ (j+1) (l+3) +
        ∑' c':ℕ,wP c'* U (j+1) (l+((c'+2:ℕ):ℤ))≤3* c* y
      calc 1 / 4 * ewT c L₀ (j + 1) (l + 3) + ∑' c' : ℕ, wP c' * U (j + 1) (l + ((c' + 2 : ℕ) : ℤ))
          ≤ 1 / 4 * (c * y * z ^ 3) + 3 * c * y * ((z / (2 - z)) ^ 2 - 1 / 4 * z ^ (1 + 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1
        _= c* y*(z^3/4+3*((z/(2- z))^2-1/4* z^(1+2))):=by ring
        _≤ c* y*3:=mul_le_mul_of_nonneg_left qds hcy
        _=3* c* y:=by ring
  have h1:=Zcn (fun j l=>(Zk2 hc L₀ j l).1)
    (fun j l=>(Zk2 hc L₀ j l).2) hU0 hUB qgx j l
  have h2:=Zpa (fun j l=>(Zk2 hc L₀ j l).1) (fun j l=>(Zk2 hc L₀ j l).2) j l
  unfold ewT
  refine le_min h2 (h1.trans (min_le_right _ _))
lemma Zf1 (L:ℤ) (R:ℕ) :
    ∀ q j l, Zsf q (fun _ l' => if L + R < l' then (1 : ℝ) else 0) j l ≤
      ewT (3^ q) (L+ R) j l
  | 0, j, l => by
    show (if L+ R < l then (1:ℝ) else 0)≤ _
    unfold ewT
    split_ifs with h
    · refine le_min le_rfl ?_
      simp only [pow_zero,one_mul]
      exact one_le_zpow₀ (by norm_num) (by omega)
    · exact le_min zero_le_one (by positivity)
  | q + 1, j, l => by
    have ih:=Zf1 L R q
    have hb:=Zig (B:=1) (g:=fun _ l'=>if L+ R < l' then (1:ℝ) else 0)
      (fun _ _=>by split_ifs <;> norm_num) (fun _ _=>by split_ifs <;> norm_num) q
    show Zr8 _ j l≤ _
    refine (Zlu (fun a b=>(hb a b).1) (fun a b=>(hb a b).2)
      (fun a b=>(Zk2 (by positivity) _ a b).1)
      (fun a b=>(Zk2 (by positivity) _ a b).2) ih j l).trans ?_
    refine (Zmo (by positivity) _ j l).trans (le_of_eq ?_)
    rw [pow_succ]; ring_nf
theorem Zcc (L:ℤ) (R p:ℕ) (j:ℕ) (l:ℤ) (hl:l≤ L) :
  fpE (Zsf p (fun _ l'=>if L+ R < l' then (1:ℝ) else 0)) L j l ≤
   28*3^ p*(26/25:ℝ)^(-(R:ℤ)):=by
 set z:ℝ:=26/25 with hz
 have hz0:0 < z:=by norm_num [z]
 set G:ℕ→ ℤ→ ℝ:=fun _ l'=>if L+ R < l' then (1:ℝ) else 0
 have hb:=Zig (B:=1) (g:=G) (fun _ _=>by simp only [G]; split_ifs <;> norm_num)
  (fun _ _=>by simp only [G]; split_ifs <;> norm_num) p
 have h1:=Zpc le_rfl le_rfl (fun a b=>(hb a b).1) (fun a b=>(hb a b).2)
  (fun a b=>(Zk2 (by positivity) (L+ R) a b).1)
  (fun a b=>(Zk2 (by positivity) (L+ R) a b).2) (Zf1 L R p) L _ j l rfl
 set a:ℝ:=3^ p* z^(-(R:ℤ)) with ha
 have ha0:0 < a:=by positivity
 have he:∀ j' l',ewT (3^ p) (L+ R) j' l'= a* min (1/ a) (z^(l'- L)):=by
  intro j' l'
  unfold ewT
  rw [mul_min_of_nonneg _ _ ha0.le,mul_one_div_cancel ha0.ne']
  congr 1
  rw [ha,mul_assoc,← zpow_add₀ hz0.ne']; congr 2; ring
 have h2:fpE (ewT (3^ p) (L+ R)) L j l= a* fpE (fun _ l'=>min (1/ a) (z^(l'- L))) L j l:=by
  rw [← Zmm]; congr 1; funext j' l'; exact he j' l'
 have h3:=Zgy (g:=fun _ l'=>min (1/ a) (z^(l'- L))) (T:=1/ a)
  (fun _ _=>le_min (by positivity) (by positivity)) (fun _ _=>min_le_left _ _)
  (fun _ _ _=>min_le_right _ _) j l hl
 calc fpE (Zsf p G) L j l≤ a* fpE (fun _ l'=>min (1/ a) (z^(l'- L))) L j l:=h1.trans h2.le
  _≤ a*28:=mul_le_mul_of_nonneg_left h3 ha0.le
  _= _:=by rw [ha]; ring
end TaoCollatz
end Tao_Sec7Lemma710Tail

section Tao_Sec7Lemma710Geom
open Finset
namespace TaoCollatz
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
structure BigPt (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j₀:ℕ) (l₀:ℤ) (R:ℕ) (S:ℝ)
  (v:ℕ× ℤ):Prop where
 blk:Blk n ε ξ v.1 v.2
 size:S≤ Zqo n ε ξ v
 above:(Znq n ε ξ (j₀,l₀)).2 < v.2
 below:v.2≤(Znq n ε ξ (j₀,l₀)).2+ R
 right:j₀+ R+1≤ v.1
 jbound:((v.1:ℝ)- j₀)* Real.log 9≤(((Znq n ε ξ (j₀,l₀)).2:ℝ)- l₀)* Real.log 2
lemma Za6:Real.log 2≤ Real.log 9 :=
 Real.log_le_log (by norm_num) (by norm_num)
lemma Zi:Real.log 9≤4* Real.log 2:=by
 have h:Real.log 16=4* Real.log 2:=by
  rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
 rw [← h]; exact Real.log_le_log (by norm_num) (by norm_num)
lemma Zq9 (hε:18* ε≤1/100):(18:ℝ)^1* ε≤1/100:=by simpa using hε
lemma Zgd {p q:ℕ× ℤ}:q∈ Zry n ε ξ p ↔
 (Znq n ε ξ p).1≤ q.1∧ q.2≤(Znq n ε ξ p).2 ∧
 ((q.1:ℝ)-(Znq n ε ξ p).1)* Real.log 9 +
      (((Znq n ε ξ p).2:ℝ)- q.2)* Real.log 2≤ Zqo n ε ξ p:=Iff.rfl
variable (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
include hn hξ qb hε
theorem Zof {j₀:ℕ} {l₀:ℤ} {R:ℕ} {S:ℝ} {v:ℕ× ℤ} (qx:Blk n ε ξ j₀ l₀)
  (hv:BigPt n ε ξ j₀ l₀ R S v) :
  Zqo n ε ξ v <
    (((Znq n ε ξ v).2:ℝ)-(Znq n ε ξ (j₀,l₀)).2)* Real.log 2:=by
 have hρ:=Zq9 hε
 set L:=(Znq n ε ξ (j₀,l₀)).2 with hL
 set c:=Znq n ε ξ v with hc
 have qkx:=Zp5 hn hξ qb le_rfl hρ v hv.blk
 have qo7:=Zp5 hn hξ qb le_rfl hρ (j₀,l₀) qx
 obtain ⟨hv1,hv2,hv3⟩:=Zgd.mp qkx.1
 obtain ⟨h01,h02,h03⟩:=Zgd.mp qo7.1
 simp only at hv1 hv2 hv3 h01 h02 h03
 have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
 have qpj:=Za6
 by_contra hcon
 push Not at hcon
 have hRv:R≤ v.1:=by have:=hv.right; omega
 set q:ℕ× ℤ:=(max c.1 (v.1- R),L) with hq
 have hab:=hv.above
 have hbe:=hv.below
 have hq1:q∈ Zry n ε ξ v:=by
  rw [Zgd]
  refine ⟨le_max_left _ _,by simp only [hq]; omega,?_⟩
  simp only [hq]
  rcases le_total c.1 (v.1- R) with hm | hm
  · rw [max_eq_right hm,Nat.cast_sub hRv]
    have:((v.2:ℝ)- L)≤ R:=by
        have:v.2- L≤(R:ℤ):=by omega
        exact_mod_cast this
    have hR0:(0:ℝ)≤ R:=by positivity
    nlinarith
  · rw [max_eq_left hm]; linarith [hcon]
 have hq2:q∈ Zry n ε ξ (j₀,l₀):=by
  rw [Zgd]
  have hjR:=hv.right
  refine ⟨le_trans (by omega:(Znq n ε ξ (j₀,l₀)).1≤ v.1- R) (le_max_right _ _),
    by simp only [hq]; exact le_rfl,?_⟩
  simp only [hq,← hL,sub_self,zero_mul,add_zero]
  have hqv:((max c.1 (v.1- R):ℕ):ℝ)≤ v.1:=by
    exact_mod_cast max_le hv1 (Nat.sub_le _ _)
  have hl9:0 < Real.log 9:=Real.log_pos (by norm_num)
  have:=hv.jbound
  rw [← hL] at this
  nlinarith
 have heq:=Zdh hn hξ qb le_rfl hρ hv.blk qx hq1 hq2
 have qgy:v∈ Zry n ε ξ (j₀,l₀):=heq ▸ qkx.1
 have:=(Zgd.mp qgy).2.1
 omega
theorem Zki {j₀:ℕ} {l₀:ℤ} {R:ℕ} {S:ℝ} {v q:ℕ× ℤ} (qx:Blk n ε ξ j₀ l₀)
  (hv:BigPt n ε ξ j₀ l₀ R S v) (hq:q∈ Zry n ε ξ v)
  (hql:(Znq n ε ξ (j₀,l₀)).2 < q.2) (hqR:q.2≤(Znq n ε ξ (j₀,l₀)).2+ R) :
  (Znq n ε ξ v).1≤ q.1∧ q.1 < (Znq n ε ξ v).1+ R:=by
 have htip:=Zof hn hξ qb hε qx hv
 obtain ⟨h1,h2,h3⟩:=Zgd.mp hq
 refine ⟨h1,?_⟩
 have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
 have hl9:0 < Real.log 9:=Real.log_pos (by norm_num)
 have qpj:=Za6
 have hqL:((q.2:ℝ)-(Znq n ε ξ (j₀,l₀)).2)≤ R:=by
  have:q.2-(Znq n ε ξ (j₀,l₀)).2≤(R:ℤ):=by omega
  exact_mod_cast this
 have q9:((q.1:ℝ)-(Znq n ε ξ v).1)* Real.log 9 < R* Real.log 9:=by nlinarith
 have:=lt_of_mul_lt_mul_right q9 hl9.le
 have:(q.1:ℝ) < (Znq n ε ξ v).1+ R:=by linarith
 exact_mod_cast this
theorem Zpk {j₀:ℕ} {l₀:ℤ} {R:ℕ} {S:ℝ} {v v':ℕ× ℤ} (qx:Blk n ε ξ j₀ l₀)
  (hv:BigPt n ε ξ j₀ l₀ R S v) (hv':BigPt n ε ξ j₀ l₀ R S v') {N:ℕ}
  (hN:((R:ℝ)+ N)* Real.log 2 < S)
  (hcc:(Znq n ε ξ v).1≤(Znq n ε ξ v').1)
  (hd:(((Znq n ε ξ v').1:ℝ)-(Znq n ε ξ v).1)* Real.log 9≤ N* Real.log 2) :
  Zry n ε ξ v= Zry n ε ξ v':=by
 have hρ:=Zq9 hε
 set L:=(Znq n ε ξ (j₀,l₀)).2 with hL
 have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
 have hl9:0 < Real.log 9:=Real.log_pos (by norm_num)
 set lam:ℤ:=L+ R+ N with qon
 have qed:∀ {u:ℕ× ℤ},BigPt n ε ξ j₀ l₀ R S u→ lam≤(Znq n ε ξ u).2:=by
  intro u hu
  have h1:=Zof hn hξ qb hε qx hu
  have h2:=hu.size
  have:((R:ℝ)+ N) < ((Znq n ε ξ u).2:ℝ)- L:=by
   by_contra hc; push Not at hc
   have:=mul_le_mul_of_nonneg_right hc hl2.le
   linarith
  have:((R:ℤ)+ N) < (Znq n ε ξ u).2- L:=by exact_mod_cast this
  omega
 obtain ⟨hv1,hv2,hv3⟩:=Zgd.mp (Zp5 hn hξ qb le_rfl hρ v hv.blk).1
 obtain ⟨qos,hv2',hv3'⟩:=Zgd.mp (Zp5 hn hξ qb le_rfl hρ v' hv'.blk).1
 have hbe:=hv.below
 have hbe':=hv'.below
 set x:ℕ× ℤ:=((Znq n ε ξ v').1,lam) with hx
 have hx1:x∈ Zry n ε ξ v:=by
  rw [Zgd]
  refine ⟨hcc,qed hv,?_⟩
  simp only [hx]
  have hlv:(N:ℝ)≤(lam:ℝ)- v.2:=by
   have:(N:ℤ)≤ lam- v.2:=by omega
   exact_mod_cast this
  have hvc:0≤((v.1:ℝ)-(Znq n ε ξ v).1)* Real.log 9:=by
   have:((Znq n ε ξ v).1:ℝ)≤ v.1:=by exact_mod_cast hv1
   nlinarith
  nlinarith
 have hx2:x∈ Zry n ε ξ v':=by
  rw [Zgd]
  refine ⟨le_rfl,qed hv',?_⟩
  simp only [hx,sub_self,zero_mul,zero_add]
  have hlv:(v'.2:ℝ)≤ lam:=by
   have:v'.2≤ lam:=by omega
   exact_mod_cast this
  have hvc:0≤((v'.1:ℝ)-(Znq n ε ξ v').1)* Real.log 9:=by
   have:((Znq n ε ξ v').1:ℝ)≤ v'.1:=by exact_mod_cast qos
   nlinarith
  nlinarith
 exact Zdh hn hξ qb le_rfl hρ hv.blk hv'.blk hx1 hx2
open Classical in
theorem Zkf {j₀ : ℕ} {l₀ : ℤ} {R : ℕ} {S : ℝ} (qx : Blk n ε ξ j₀ l₀) (A : Set ℕ)
    (hA:∀ a∈ A,(j₀ < a∧ a < j₀+ R+1)∨∃ v,BigPt n ε ξ j₀ l₀ R S v∧ v.1= a)
    {N K:ℕ} (hN:((R:ℝ)+ N)* Real.log 2 < S) (hKN:4*(K+2* R)≤ N) (x:ℕ) :
    ((Ico x (x+ K)).filter (Zr1 A R)).card≤4* R:=by
  set T:=(Ico x (x+ K)).filter (Zr1 A R) with hT
  have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hl94:=Zi
  have hρ:=Zq9 hε
  have qcs:∀ j∈ T,∃ a∈ A,j≤ a∧ a≤ j+ R:=by
    intro j hj
    simp only [hT,Finset.mem_filter] at hj
    obtain ⟨a,ha,h1,h2⟩:=hj.2
    exact ⟨a,ha,h1,by omega⟩
  have qij:∀ j∈ T,j < j₀+ R+1→ j∈ Ico (j₀+1- R) (j₀+ R+1):=by
    intro j hj hjl
    obtain ⟨a,ha,h1,h2⟩:=qcs j hj
    simp only [Finset.mem_Ico]
    refine ⟨?_,hjl⟩
    rcases hA a ha with h | ⟨v,hv,rfl⟩
    · omega
    · have:=hv.right; omega
  by_cases qs:∃ j∈ T,j₀+ R+1≤ j
  · obtain ⟨js, hjs,hjsR⟩:=qs
    obtain ⟨as,has,has1,has2⟩:=qcs js hjs
    obtain ⟨vs,hvs,hvsa⟩:∃ v,BigPt n ε ξ j₀ l₀ R S v∧ v.1= as:=by
      rcases hA as has with h | h
      · omega
      · exact h
    set cs:=(Znq n ε ξ vs).1 with hcs
    have hns:=Zki hn hξ qb hε qx hvs (Zp5 hn hξ qb le_rfl hρ vs hvs.blk).1
      hvs.above hvs.below
    have q8 : T ⊆ Ico (j₀ + 1 - R) (j₀ + R + 1) ∪ Ico (cs - R) (cs + R) := by
      intro j hj
      rw [Finset.mem_union]
      by_cases hjl:j < j₀+ R+1
      · exact Or.inl (qij j hj hjl)
      · right
        obtain ⟨a,ha,h1,h2⟩:=qcs j hj
        obtain ⟨v,hv,hva⟩:∃ v,BigPt n ε ξ j₀ l₀ R S v∧ v.1= a:=by
          rcases hA a ha with h | h
          · omega
          · exact h
        have hnv:=Zki hn hξ qb hε qx hv (Zp5 hn hξ qb le_rfl hρ v hv.blk).1
          hv.above hv.below
        have hjx:j∈ Ico x (x+ K):=(Finset.mem_filter.mp hj).1
        have qpe:js∈ Ico x (x+ K):=(Finset.mem_filter.mp hjs).1
        simp only [Finset.mem_Ico] at hjx qpe
        have heq : Zry n ε ξ v = Zry n ε ξ vs := by
          rcases le_total (Znq n ε ξ v).1 cs with hc | hc
          · refine Zpk hn hξ qb hε qx hv hvs hN hc ?_
            have hd:cs-(Znq n ε ξ v).1≤ K+2* R:=by omega
            have hd' : ((cs : ℝ) - (Znq n ε ξ v).1) ≤ K + 2 * R := by
              have:((cs-(Znq n ε ξ v).1:ℕ):ℝ)≤((K+2* R:ℕ):ℝ):=by
                exact_mod_cast hd
              rw [Nat.cast_sub hc] at this; push_cast at this; exact this
            have qok:4*((K:ℝ)+2* R)≤ N:=by exact_mod_cast hKN
            have hl9:0 < Real.log 9:=Real.log_pos (by norm_num)
            nlinarith
          · refine (Zpk hn hξ qb hε qx hvs hv hN hc ?_).symm
            have hd:(Znq n ε ξ v).1- cs≤ K+2* R:=by omega
            have hd' : (((Znq n ε ξ v).1 : ℝ) - cs) ≤ K + 2 * R := by
              have:(((Znq n ε ξ v).1- cs:ℕ):ℝ)≤((K+2* R:ℕ):ℝ):=by
                exact_mod_cast hd
              rw [Nat.cast_sub hc] at this; push_cast at this; exact this
            have qok:4*((K:ℝ)+2* R)≤ N:=by exact_mod_cast hKN
            have hl9:0 < Real.log 9:=Real.log_pos (by norm_num)
            nlinarith
        have qgy:v∈ Zry n ε ξ vs:=heq ▸ (Zp5 hn hξ qb le_rfl hρ v hv.blk).1
        have:=Zki hn hξ qb hε qx hvs qgy hv.above hv.below
        simp only [Finset.mem_Ico]
        omega
    calc T.card≤(Ico (j₀+1- R) (j₀+ R+1)∪ Ico (cs- R) (cs+ R)).card :=
          Finset.card_le_card q8
      _ ≤ (Ico (j₀+1- R) (j₀+ R+1)).card+(Ico (cs- R) (cs+ R)).card :=
          Finset.card_union_le _ _
      _≤4* R:=by simp only [Nat.card_Ico]; omega
  · push Not at qs
    have q8:T⊆ Ico (j₀+1- R) (j₀+ R+1):=fun j hj=>qij j hj (qs j hj)
    calc T.card≤(Ico (j₀+1- R) (j₀+ R+1)).card:=Finset.card_le_card q8
      _≤4* R:=by simp only [Nat.card_Ico]; omega
end
end TaoCollatz
end Tao_Sec7Lemma710Geom

section Tao_Sec7Lemma710
open Finset
namespace TaoCollatz
section
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma Zg3 (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
     (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') :
     ∀ p j l,Zsf p (fun j l=>g j l+ g' j l) j l= Zsf p g j l+ Zsf p g' j l
   | 0,_,_=>rfl
   | p+1,j,l=>by
     have ih:Zsf p (fun j l=>g j l+ g' j l)= fun j l=>Zsf p g j l+ Zsf p g' j l :=
      funext fun a=>funext fun b=>Zg3 qa qc qe qf p a b
     have b1:=Zig qa qc p
     have b2:=Zig qe qf p
     show Zr8 (Zsf p (fun j l=>g j l+ g' j l)) j l= Zr8 (Zsf p g) j l+ Zr8 (Zsf p g') j l
     rw [ih]
     exact Zhx (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
      (fun a b=>(b2 a b).2) j l
lemma Zdr (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') :
    ∀ p j l, (∀ j' l', (j' = j ∧ l' = l) ∨ Reg j l j' l' → g j' l' ≤ g' j' l') →
      Zsf p g j l≤ Zsf p g' j l
  | 0,j,l,h=>h j l (Or.inl ⟨rfl,rfl⟩)
  | p + 1, j, l, h => by
    have b1:=Zig qa qc p
    have b2:=Zig qe qf p
    refine Zfk (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
      (fun a b=>(b2 a b).2) j l (fun j' l' hr=>?_)
    refine Zdr qa qc qe qf p j' l' (fun j'' l'' h''=>h j'' l'' (Or.inr ?_))
    rcases h'' with ⟨e1,e2⟩ | h3
    · subst e1 e2; exact hr
    · exact hr.trans h3
end
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
open Classical
noncomputable def Zsw (j₀:ℕ) (l₀:ℤ) (ρ:ℕ) (j:ℕ) (l':ℤ):ℝ :=
 if 7*(ρ:ℤ)≤10*((j:ℤ)- j₀)-3*(l'- l₀) then 1 else 0
noncomputable def g3F (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (S:ℝ) (j₀:ℕ) (l₀ L:ℤ) (R ρ:ℕ)
  (j:ℕ) (l':ℤ):ℝ :=
 if Zq6 n ε ξ S j l'=1∧ L < l'∧ l'≤ L+ R∧ j₀ < j ∧
  10*((j:ℤ)- j₀)≤3*(L- l₀)+8* R+7* ρ then 1 else 0
lemma Zrv (P:Prop) [Decidable P]:0≤(if P then (1:ℝ) else 0)∧(if P then (1:ℝ) else 0)≤1:=by
 split_ifs <;> norm_num
theorem Zde (S : ℝ) (j₀ : ℕ) (l L : ℤ) (R ρ p : ℕ) :
    fpE (Zsf p (Zq6 n ε ξ S)) L j₀ l ≤
      fpE (Zsf p (fun _ l'=>if L+ R < l' then (1:ℝ) else 0)) L j₀ l +
      fpE (Zsw j₀ l ρ) L j₀ l+ fpE (Zsf p (g3F n ε ξ S j₀ l L R ρ)) L j₀ l:=by
  set G:ℕ→ ℤ→ ℝ:=fun _ l'=>if L+ R < l' then (1:ℝ) else 0 with hG
  set g3:=g3F n ε ξ S j₀ l L R ρ with hg3
  have bG:∀ j l',0≤ G j l'∧ G j l'≤1:=fun _ _=>Zrv _
  have b3:∀ j l',0≤ g3 j l'∧ g3 j l'≤1:=fun _ _=>Zrv _
  have bb:∀ j l',0≤ Zsw j₀ l ρ j l'∧ Zsw j₀ l ρ j l'≤1:=fun _ _=>Zrv _
  have bI:∀ j l',0≤ Zq6 n ε ξ S j l'∧ Zq6 n ε ξ S j l'≤1:=fun _ _=>Zrv _
  have iG:=Zig (fun a b=>(bG a b).1) (fun a b=>(bG a b).2) p
  have i3:=Zig (fun a b=>(b3 a b).1) (fun a b=>(b3 a b).2) p
  have iI:=Zig (fun a b=>(bI a b).1) (fun a b=>(bI a b).2) p
  have hpt : ∀ je le, Zru L j₀ l je le →
      Zsf p (Zq6 n ε ξ S) je le≤(Zsf p G je le+ Zsw j₀ l ρ je le)+ Zsf p g3 je le:=by
    rintro je le ⟨hLe,hj,hl⟩
    by_cases hb:7*(ρ:ℤ)≤10*((je:ℤ)- j₀)-3*(le- l)
    · have:Zsw j₀ l ρ je le=1:=by unfold Zsw; rw [if_pos hb]
      rw [this]; linarith [(iI je le).2,(iG je le).1,(i3 je le).1]
    · have hb0 : Zsw j₀ l ρ je le = 0 := by unfold Zsw; rw [if_neg hb]
      have qal := Zdr (g := Zq6 n ε ξ S) (g' := fun j l' => G j l' + g3 j l')
        (fun a b=>(bI a b).1) (fun a b=>(bI a b).2)
        (fun a b=>add_nonneg (bG a b).1 (b3 a b).1) (fun a b=>add_le_add (bG a b).2 (b3 a b).2)
        p je le (by
          intro j' l' hr
          have hr':je≤ j'∧ le≤ l'∧2*((j':ℤ)- je)≤ l'- le:=by
            rcases hr with ⟨rfl,rfl⟩ | ⟨h1,h2⟩
            · omega
            · omega
          by_cases hGc:L+ R < l'
          · have:G j' l'=1:=by simp only [hG]; rw [if_pos hGc]
            rw [this]; linarith [(bI j' l').2,(b3 j' l').1]
          · have hG0 : G j' l' = 0 := by simp only [hG]; rw [if_neg hGc]
            rw [hG0,zero_add]
            by_cases hbi:Zq6 n ε ξ S j' l'=1
            · have:g3 j' l'=1:=by
                simp only [hg3,g3F]
                rw [if_pos ⟨hbi,by omega,by omega,by omega,by omega⟩]
              rw [this,hbi]
            · have:Zq6 n ε ξ S j' l'=0:=by
                unfold Zq6 at hbi ⊢; split_ifs at hbi ⊢ <;> simp_all
              rw [this]; exact (b3 j' l').1)
      rw [Zg3 (fun a b => (bG a b).1) (fun a b => (bG a b).2) (fun a b => (b3 a b).1)
        (fun a b=>(b3 a b).2)] at qal
      rw [hb0]; linarith
  have h1:=Zhu (B:=1) (B':=3) le_rfl (fun a b=>(iI a b).1) (fun a b=>(iI a b).2)
    (by norm_num) (fun a b=>add_nonneg (add_nonneg (iG a b).1 (bb a b).1) (i3 a b).1)
    (fun a b=>by linarith [(iG a b).2,(bb a b).2,(i3 a b).2]) L j₀ l hpt
  rw [Zov (B := 2) (B' := 1) (by norm_num) le_rfl
    (fun a b=>add_nonneg (iG a b).1 (bb a b).1) (fun a b=>by linarith [(iG a b).2,(bb a b).2])
    (fun a b=>(i3 a b).1) (fun a b=>(i3 a b).2),
    Zov (B:=1) (B':=1) le_rfl le_rfl (fun a b=>(iG a b).1) (fun a b=>(iG a b).2)
    (fun a b=>(bb a b).1) (fun a b=>(bb a b).2)] at h1
  exact h1
lemma Zjn (j₀:ℕ) (l L:ℤ) (ρ:ℕ) :
  fpE (Zsw j₀ l ρ) L j₀ l≤(51/50:ℝ)^(-(7*(ρ:ℤ))):=by
 refine Zno (fun _ _=>(Zrv _).1) (fun _ _=>(Zrv _).2) ρ j₀ l L (fun j l'=>?_)
 unfold VJ
 split_ifs with h
 · exact one_le_zpow₀ (by norm_num) (by omega)
 · positivity
end
lemma Zay:∃ C₀:ℕ,∀ m:ℕ,C₀≤ m →
  2000*((m:ℝ)+1)^(4/5:ℝ)≤((m:ℝ)+1)/ Real.log ((m:ℝ)+1)^2:=by
 have h:=(isLittleO_log_rpow_atTop (r:=1/10) (by norm_num)).bound
  (c:=1/45) (by norm_num)
 obtain ⟨X,hX⟩:=Filter.eventually_atTop.mp (h.and (Filter.eventually_ge_atTop 2))
 refine ⟨⌈X⌉₊,fun m hm=>?_⟩
 set x:ℝ:=(m:ℝ)+1 with hx
 have hxX:X≤ x:=by
  have:=Nat.le_ceil X
  have:(⌈X⌉₊:ℝ)≤ m:=by exact_mod_cast hm
  linarith
 obtain ⟨h1,h2⟩:=hX x hxX
 have qu:0 < x:=by linarith
 have qm:0 < Real.log x:=Real.log_pos (by linarith)
 have hr0:0 < x^(1/10:ℝ):=Real.rpow_pos_of_pos qu _
 rw [Real.norm_of_nonneg qm.le,Real.norm_of_nonneg hr0.le] at h1
 have hsq:Real.log x^2≤ x^(1/5:ℝ)/2025:=by
  have:x^(1/5:ℝ)=(x^(1/10:ℝ))^2:=by
      rw [← Real.rpow_natCast,← Real.rpow_mul qu.le]; norm_num
  rw [this]; nlinarith
 rw [le_div_iff₀ (by positivity)]
 have qoj:x^(4/5:ℝ)* x^(1/5:ℝ)= x:=by
  rw [← Real.rpow_add qu]; norm_num
 have h45:0≤ x^(4/5:ℝ):=by positivity
 calc 2000* x^(4/5:ℝ)* Real.log x^2≤2000* x^(4/5:ℝ)*(x^(1/5:ℝ)/2025) :=
       mul_le_mul_of_nonneg_left hsq (by positivity)
  _=2000/2025*(x^(4/5:ℝ)* x^(1/5:ℝ)):=by ring
  _≤ x:=by rw [qoj]; nlinarith
lemma Zhg {p R:ℕ} {r:ℝ} (hr:(p:ℝ)≤ r) (hR:60* r≤ R) :
     (3:ℝ)^ p*(26/25:ℝ)^(-(R:ℤ))≤ Real.exp (-r):=by
 have hr0:0≤ r:=le_trans (Nat.cast_nonneg p) hr
 have he:Real.exp 1 < 2.7182818286:=Real.exp_one_lt_d9
 have qii:3* Real.exp 1≤(26/25:ℝ)^60:=by
     have:(3:ℝ)*2.7182818286≤(26/25:ℝ)^60:=by norm_num
     linarith
 have h1:(3* Real.exp 1)^ r≤((26/25:ℝ)^60)^ r :=
     Real.rpow_le_rpow (by positivity) qii hr0
 have h2:((26/25:ℝ)^60)^ r=(26/25:ℝ)^(60* r):=by
     rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
 have h3:(26/25:ℝ)^(60* r)≤(26/25:ℝ)^(R:ℝ) :=
     Real.rpow_le_rpow_of_exponent_le (by norm_num) hR
 have h4:(3* Real.exp 1)^ r=3^ r* Real.exp r:=by
     rw [Real.mul_rpow (by norm_num) (by positivity),Real.exp_one_rpow]
 have h5:(3:ℝ)^(p:ℝ)≤3^ r:=Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
 rw [Real.rpow_natCast] at h3 h5
 have qb3:(3:ℝ)^ p* Real.exp r≤(26/25:ℝ)^ R:=by
     have:=Real.exp_pos r
     nlinarith
 rw [zpow_neg,zpow_natCast,Real.exp_neg]
 rw [show (3:ℝ)^ p*((26/25:ℝ)^ R)⁻¹=3^ p/(26/25:ℝ)^ R by ring,
     div_le_iff₀ (by positivity)]
 calc (3:ℝ)^ p=3^ p* Real.exp r*(Real.exp r)⁻¹:=by
       rw [mul_assoc,mul_inv_cancel₀ (Real.exp_pos r).ne',mul_one]
     _≤(26/25:ℝ)^ R*(Real.exp r)⁻¹ :=
       mul_le_mul_of_nonneg_right qb3 (inv_nonneg.mpr (Real.exp_pos r).le)
     _= _:=by ring
set_option maxHeartbeats 2000000 in
open Classical in
theorem Zo7 {ε:ℝ} (qb:0 < ε) (hε:18* ε≤1/100):Zpm ε:=by
  obtain ⟨C₀,hC₀⟩:=Zay
  refine ⟨11000,1,one_pos,C₀+2,?_⟩
  intro n hn ξ hξ m hm ql l hDB p S a hS1 hSM _hp ha
  set M:ℝ:=(m:ℝ)+1 with qa0
  set j₀:=n/2-(m+1) with hj₀
  set L:=Zsy n ε ξ j₀ l with qlu
  set r:ℝ:=a^2*(1+ p) with hr
  rw [one_mul]
  have hp0:(0:ℝ)≤ p:=Nat.cast_nonneg p
  have hr1:1≤ r:=by
    have:1≤ a^2:=one_le_pow₀ ha
    nlinarith
  have hpr:(p:ℝ)≤ r:=by
    have:1≤ a^2:=one_le_pow₀ ha
    nlinarith
  have q5:0 < S:=by linarith
  have bI:∀ j l',0≤ Zq6 n ε ξ S j l'∧ Zq6 n ε ξ S j l'≤1:=fun _ _=>Zrv _
  have iI:=Zig (fun a b=>(bI a b).1) (fun a b=>(bI a b).2) p
  have hF1:fpE (Zsf p (Zq6 n ε ξ S)) L j₀ l≤1 :=
    Zrc le_rfl (fun a b=>(iI a b).1) (fun a b=>(iI a b).2) L j₀ l
  have hexp0:0≤11000* Real.exp (-r):=by positivity
  have hrw:11000* a^2*(1+ p)/ S=11000* r/ S:=by rw [hr]; ring
  rw [hrw]
  by_cases qix:1≤11000* r/ S
  · linarith
  push Not at qix
  have hrS:11000* r < S:=by rwa [div_lt_one q5] at qix
  obtain ⟨hj1,qx,qe8⟩:=hDB
  have hLtop:L=(Znq n ε ξ (j₀,l)).2:=rfl
  set s:ℤ:=L- l with qa1
  have qiy:(Zsa n ε ξ j₀ l:ℝ)= s:=by
    simp only [Zsa,qa1,qlu,Zsy]
  rw [qiy] at qe8
  have hev:=hC₀ m (by omega)
  have hM1:1≤ M:=by simp only [qa0]; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hS2:S^2≤ M^(4/5:ℝ):=by
    have h:=pow_le_pow_left₀ q5.le hSM 2
    rw [← Real.rpow_natCast (M^(2/5:ℝ)),← Real.rpow_mul (by linarith)] at h
    norm_num at h; exact h
  have hsS:2000* S^2 < (s:ℝ):=by linarith
  have hS11:11000≤ S:=by linarith
  have hSsq:S≤ S^2:=by nlinarith
  have qn:0 < s:=by
    have:(0:ℝ) < s:=by nlinarith
    exact_mod_cast this
  have hl:l≤ L:=by omega
  set R:ℕ:=⌈60* r⌉₊ with hRdef
  have hR1:60* r≤ R:=Nat.le_ceil _
  have hR2:(R:ℝ) < 60* r+1:=Nat.ceil_lt_add_one (by positivity)
  have hR61:(R:ℝ)≤61* r:=by linarith
  have hRS:(R:ℝ)≤ S/180:=by linarith
  set ρ:ℕ:=s.toNat/200 with qly
  have hst:((s.toNat:ℕ):ℝ)= s:=by
    have:((s.toNat:ℕ):ℤ)= s:=Int.toNat_of_nonneg qn.le
    exact_mod_cast this
  have hρ1:(ρ:ℝ)*200≤ s:=by
    have:ρ*200≤ s.toNat:=Nat.div_mul_le_self _ _
    rw [← hst]; exact_mod_cast this
  have hρ2:(s:ℝ) < (ρ+1)*200:=by
    have:s.toNat < (ρ+1)*200:=by simp only [qly]; omega
    rw [← hst]; exact_mod_cast this
  set N:ℕ:=⌊S⌋₊ with hNdef
  have hN1:(N:ℝ)≤ S:=Nat.floor_le q5.le
  have hN2:S-1 < N:=by have:=Nat.lt_floor_add_one S; linarith
  have hN4:(S-5)/4 < ((N/4:ℕ):ℝ):=by
    have h1:N < 4*(N/4)+4:=by omega
    have h2:(N:ℝ) < 4*((N/4:ℕ):ℝ)+4:=by exact_mod_cast h1
    linarith
  have h2R:2* R≤ N/4:=by
    have:((2* R:ℕ):ℝ) < ((N/4:ℕ):ℝ):=by push_cast; linarith
    exact_mod_cast this.le
  set K:ℕ:=N/4-2* R with qc8
  have qkj:(K:ℝ)=((N/4:ℕ):ℝ)-2* R:=by
    simp only [qc8]; rw [Nat.cast_sub h2R]; push_cast; ring
  have hK8:S/8≤ K:=by rw [qkj]; linarith
  have hK1:1≤ K:=by
    have:(1:ℝ)≤ K:=by linarith
    exact_mod_cast this
  have hKN:4*(K+2* R)≤ N:=by simp only [qc8]; omega
  have hl2lt:=Real.log_two_lt_d9
  have qf3:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hNS:((R:ℝ)+ N)* Real.log 2 < S:=by
    have h1:((R:ℝ)+ N)≤181/180* S:=by linarith
    calc ((R:ℝ)+ N)* Real.log 2≤181/180* S* Real.log 2 :=
          mul_le_mul_of_nonneg_right h1 qf3.le
      _ < S:=by
          have h3:Real.log 2 < 180/181:=by linarith
          have:=mul_lt_mul_of_pos_left h3 (by positivity:(0:ℝ) < 181/180* S)
          linarith
  have hl9:10* Real.log 9≤32* Real.log 2:=by
    have:=Real.log_le_log (by norm_num:(0:ℝ) < 9^10) (by norm_num:(9:ℝ)^10≤2^32)
    rw [Real.log_pow,Real.log_pow] at this; push_cast at this; linarith
  have qac:=Zde (n:=n) (ε:=ε) (ξ:=ξ) S j₀ l L R ρ p
  have T1:=Zcc L R p j₀ l hl
  have T1':28*3^ p*(26/25:ℝ)^(-(R:ℤ))≤28* Real.exp (-r):=by
    have:=Zhg hpr hR1
    rw [mul_assoc]; linarith
  have T2:=Zjn j₀ l L ρ
  have T2':(51/50:ℝ)^(-(7*(ρ:ℤ)))≤1/ S:=by
    rw [zpow_neg,show (7*(ρ:ℤ))=((7* ρ:ℕ):ℤ) by push_cast; ring,zpow_natCast]
    have hb:=one_add_mul_le_pow (show (-2:ℝ)≤1/50 by norm_num) (7* ρ)
    have q7:S≤1+((7* ρ:ℕ):ℝ)*(1/50):=by push_cast; nlinarith
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le q5
    rw [show (51/50:ℝ)=1+1/50 by norm_num]; linarith
  set g3:=g3F n ε ξ S j₀ l L R ρ with hg3
  have b3:∀ j l',0≤ g3 j l'∧ g3 j l'≤1:=fun _ _=>Zrv _
  set A:Set ℕ:={j | ∃ l',0 < g3 j l'} with hAdef
  have hgA:∀ j l',0 < g3 j l'→ j∈ A∧ L < l'∧ l'≤ L+ R:=by
    intro j l' h
    refine ⟨⟨l',h⟩,?_⟩
    simp only [hg3,g3F] at h
    split_ifs at h with hc
    · exact ⟨hc.2.1,hc.2.2.1⟩
    · norm_num at h
  have hA:∀ a∈ A,(j₀ < a∧ a < j₀+ R+1)∨∃ v,BigPt n ε ξ j₀ l R S v∧ v.1= a:=by
    rintro a ⟨l',h⟩
    simp only [hg3,g3F] at h
    split_ifs at h with hc
    swap; · norm_num at h
    obtain ⟨hbi,hL1,hL2,hja,qot⟩:=hc
    by_cases hsm:a < j₀+ R+1
    · exact Or.inl ⟨hja,hsm⟩
    · right
      refine ⟨(a,l'),?_,rfl⟩
      have hbb:Blk n ε ξ a l'∧ S≤ Zqo n ε ξ (a,l'):=by
        unfold Zq6 at hbi; split_ifs at hbi with hh
        · exact hh
        · norm_num at hbi
      refine ⟨hbb.1,hbb.2,hL1,hL2,by simp only; omega,?_⟩
      show ((a:ℝ)- j₀)* Real.log 9≤((L:ℝ)- l)* Real.log 2
      have hd':((10*((a:ℤ)- j₀):ℤ):ℝ)≤((3*(L- l)+8* R+7* ρ:ℤ):ℝ):=by
        exact_mod_cast qot
      push_cast at hd'
      have hsL:((L:ℝ)- l)= s:=by simp only [qa1]; push_cast; ring
      rw [hsL] at hd' ⊢
      have hda:(0:ℝ)≤(a:ℝ)- j₀:=by
        have:(j₀:ℝ)≤ a:=by exact_mod_cast hja.le
        linarith
      have hSs:S < (s:ℝ)/2000:=by nlinarith
      have h32:32*((a:ℝ)- j₀)≤10* s:=by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hl9 hda,mul_le_mul_of_nonneg_right h32 qf3.le]
  have qav:=fun x=>Zkf hn hξ qb hε qx A hA hNS hKN x
  have T3:=Zn9 (g:=g3) (fun a b=>(b3 a b).1) (fun a b=>(b3 a b).2) hgA hK1 qav p j₀ l hl
  have htn:(((L- l).toNat:ℕ):ℝ)= s:=hst
  rw [htn] at T3
  have hsq:1/ Real.sqrt ((s:ℝ)+1)≤1/ S:=by
    apply one_div_le_one_div_of_le q5
    have h:=Real.sqrt_le_sqrt (show S^2≤(s:ℝ)+1 by nlinarith)
    rwa [Real.sqrt_sq q5.le] at h
  have hKi:1/(K:ℝ)≤8/ S:=by
    have:=one_div_le_one_div_of_le (by positivity:0 < S/8) hK8
    rwa [one_div_div] at this
  have hR0:(0:ℝ)≤ R:=Nat.cast_nonneg R
  have T3':4*((4* R:ℕ):ℝ)*(1/ Real.sqrt ((s:ℝ)+1)+1/ K)≤144* R/ S:=by
    push_cast
    calc 4*(4*(R:ℝ))*(1/ Real.sqrt ((s:ℝ)+1)+1/ K)≤4*(4* R)*(1/ S+8/ S):=by
          gcongr
      _=144* R/ S:=by field_simp; ring
  have qa4:1/ S+144* R/ S≤8785* r/ S:=by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ q5.le
    linarith
  have hfin2:8785* r/ S≤11000* r/ S:=by
    apply div_le_div_of_nonneg_right _ q5.le; linarith
  have he0:=Real.exp_pos (-r)
  linarith
end TaoCollatz
end Tao_Sec7Lemma710

section Tao_Sec7Lemma710Final
namespace TaoCollatz
theorem taoTheorem:TaoTheorem:=by
 set ε:ℝ:=1/(18^121*100) with hε
 have qb:0 < ε:=by positivity
 have qi:(18:ℝ)^121* ε≤1/100:=by rw [hε]; field_simp; norm_num
 have h18:18* ε≤1/100:=by
  have:(18:ℝ)≤18^121:=le_self_pow₀ (by norm_num) (by norm_num)
  nlinarith
 exact Zc2 qb qi (Zo7 qb h18)
end TaoCollatz
end Tao_Sec7Lemma710Final


open CollatzConjecture Filter Topology

theorem OMA.reusedParent : OMA.R_CollatzConjecture_collatz_conjecture_R4.H1 := by
  classical
  intro d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hf : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hT := TaoCollatz.taoTheorem _ hf
  unfold TaoCollatz.HasLogDensityOne at hT
  set A : Set ℕ := {N : ℕ | 1 ≤ N ∧ (TaoCollatz.colMin N : ℝ) < Real.sqrt (N : ℝ)} with hA
  have hε : (1 : ℝ) - 1 / (4 * d) < 1 := by
    have : (0 : ℝ) < 1 / (4 * d) := by positivity
    linarith
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (hT.eventually (lt_mem_nhds hε))
  refine ⟨⌈max x0 (Real.exp (2 * d))⌉₊ + 2, fun X hX => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, X = M + 1 := ⟨X - 1, by omega⟩
  set x : ℝ := (M : ℝ) with hxdef
  have hceil : max x0 (Real.exp (2 * d)) ≤ x := by
    have h1 := Nat.le_ceil (max x0 (Real.exp (2 * d)))
    have h2 : ((⌈max x0 (Real.exp (2 * d))⌉₊ : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈max x0 (Real.exp (2 * d))⌉₊ ≤ M)
    linarith
  have hx0' : x0 ≤ x := le_trans (le_max_left _ _) hceil
  have hxe : Real.exp (2 * d) ≤ x := le_trans (le_max_right _ _) hceil
  have hexp1 : 1 ≤ Real.exp (2 * d) := Real.one_le_exp (by positivity)
  have hx1 : 1 ≤ x := le_trans hexp1 hxe
  have hlogx : 2 * (d : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp (2 * (d : ℝ))]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hlogpos : 0 < Real.log x := by linarith
  have hgood := hx0 x hx0'
  rw [lt_div_iff₀ hlogpos] at hgood
  have hfl : ⌊x⌋₊ = M := by rw [hxdef]; exact Nat.floor_natCast M
  -- harmonic bounds
  obtain ⟨_, hHup⟩ := TaoCollatz.sum_Icc_inv_bounds hx1
  rw [hfl] at hHup
  -- split H = logSum A + bad
  have hsplit : ∑ N ∈ Finset.Icc 1 M, (1 : ℝ) / N =
      TaoCollatz.logSum A x + ∑ N ∈ (Finset.Icc 1 M).filter (fun N => N ∉ A), (1 : ℝ) / N := by
    unfold TaoCollatz.logSum
    rw [hfl, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun N => N ∈ A)]
    congr 1
    simp [Finset.sum_filter]
  -- the filtered sum is bounded by bad
  have hsub : (Finset.Ico 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2) ⊆
      (Finset.Icc 1 M).filter (fun N => N ∉ A) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨h2, hM⟩, hP⟩ := hn
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro ⟨_, hlt⟩
    have hne : (Set.range fun m : ℕ => collatzStep^[m] n).Nonempty := ⟨_, ⟨0, rfl⟩⟩
    obtain ⟨i, hi⟩ := Nat.sInf_mem hne
    have hle : n ≤ (TaoCollatz.colMin n) ^ 2 := by
      have := hP i
      unfold TaoCollatz.colMin
      rw [← hi]; exact this
    have hle' : (n : ℝ) ≤ ((TaoCollatz.colMin n : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle
    have : Real.sqrt (n : ℝ) ≤ (TaoCollatz.colMin n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hle'
    linarith
  have hbadle : ∑ n ∈ (Finset.Ico 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℝ) / n ≤
      ∑ N ∈ (Finset.Icc 1 M).filter (fun N => N ∉ A), (1 : ℝ) / N :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hIco : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have key : (d : ℝ) * ∑ n ∈ (Finset.Ico 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℝ) / n <
      ∑ n ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / n := by
    rw [hIco]
    set H := ∑ N ∈ Finset.Icc 1 M, (1 : ℝ) / N
    set B := ∑ N ∈ (Finset.Icc 1 M).filter (fun N => N ∉ A), (1 : ℝ) / N
    set L := Real.log x
    have h4 : (1 - 1 / (4 * (d : ℝ))) * L = L - L / (4 * d) := by ring
    have hdB : (d : ℝ) * B ≤ d * (H - (L - L / (4 * d))) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdL : (d : ℝ) * (L / (4 * d)) = L / 4 := by field_simp
    have hS : (d : ℝ) * ∑ n ∈ (Finset.Ico 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℝ) / n ≤ d * B :=
      mul_le_mul_of_nonneg_left hbadle (by positivity)
    -- d*(H - L + L/(4d)) = d*H - d*L + L/4 < H  ⇔ (d-1) H < d L - L/4
    have hH1 : (d - 1 : ℝ) * H ≤ (d - 1) * (1 + L) := mul_le_mul_of_nonneg_left hHup (by linarith)
    nlinarith
  have hcast : (((d : ℚ) * ∑ n ∈ (Finset.Ico 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℚ) / n : ℚ) : ℝ) <
      ((∑ n ∈ Finset.Ico 1 (M + 1), (1 : ℚ) / n : ℚ) : ℝ) := by
    push_cast; exact key
  exact_mod_cast hcast

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R1.H1 := by
  obtain ⟨N, hN⟩ := OMA.reusedParent 2 (by omega)
  refine ⟨N, fun X hX => ?_⟩
  have h := hN X hX
  push_cast at h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
  simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
  exact ⟨⟨le_trans (by norm_num) hn.1.1, hn.1.2⟩, hn.2.2⟩
