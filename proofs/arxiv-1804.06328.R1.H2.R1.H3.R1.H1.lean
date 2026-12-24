import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1
import Mathlib

/-!
# A binary obstruction to cyclic formal duality

Proof by Codex d6d80914 with the final interface assembled by Codex 4e1cd5b1.

The period of the difference counts modulo two is half the group
order. It persists under repeated binary differencing of the
indicator. At a power of two the difference operator just adds a
translate, so its Nth iterate vanishes. Descending through the
iterates forces every quarter-period fiber to have even size.
Otherwise a vector on the half-period would be complementary across
its two halves, which forces an odd autocorrelation at shift one.

The absence of opposite points now gives adjacent pairs in each
occupied fiber. Two fibers of opposite parity give a repeated odd
difference. Joint work with Codex 4e1cd5b1.
-/

namespace BinaryCycle
open OMA.S_arxiv_1804_06328 Finset
variable {N : ℕ} [NeZero N]

private lemma cancel (a : ZMod 2) : a+a = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

private def diff (f : ZMod N → ZMod 2) (x : ZMod N) := f x + f (x+1)

omit [NeZero N] in
private lemma jump (f : ZMod N → ZMod 2) (k : ℕ) (x : ZMod N) :
    diff^[2^k] f x = f x + f (x+((2^k : ℕ) : ZMod N)) := by
  induction k generalizing f x with
  | zero => simp [diff]
  | succ k ih =>
    rw [pow_succ,mul_two,Function.iterate_add_apply,ih,ih,ih,Nat.cast_add,
      add_assoc x,add_assoc,← add_assoc (f (x + _)),cancel,zero_add]

private def corr (f : ZMod N → ZMod 2) (s : ZMod N) := ∑ x, f x * f (x+s)

private lemma corr_diff (f : ZMod N → ZMod 2) (s : ZMod N) :
    corr (diff f) s = corr f (s+1) + corr f (s-1) := by
  have shift (t : ZMod N) : (∑ x, f (x+1)*f (x+1+t)) = corr f t :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (by intro x; rfl)
  have e (x : ZMod N) :
      diff f x * diff f (x+s) =
      f x * f (x+s) + f (x+1)*f (x+1+s) +
        f x * f (x+(s+1)) + f (x+1)*f (x+1+(s-1)) := by
    unfold diff
    rw [show x+1+s=x+s+1 by abel,
      show x+1+(s-1)=x+s by abel,← add_assoc x s]
    ring
  unfold corr
  simp only [e,sum_add_distrib]
  rw [shift,shift]
  change corr f s + corr f s + corr f (s+1) + corr f (s-1) = _
  rw [cancel,zero_add]
  rfl

private lemma sum_cast (f : ZMod N → ZMod 2) :
    (∑ x, f x) = ∑ i ∈ range N, f i := by
  symm
  refine sum_bij' (fun i _ => (i : ZMod N)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro x _
    exact mem_range.mpr x.val_lt
  · intro i hi
    exact ZMod.val_natCast_of_lt (mem_range.mp hi)
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro i _
    rfl

omit [NeZero N] in
private lemma tel (f : ZMod N → ZMod 2) (m : ℕ) :
    (∑ i ∈ range m, (f i + f (↑i+1))) = f 0 + f m := by
  induction m with
  | zero => simp [cancel]
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,add_assoc,← add_assoc (f m),cancel,zero_add]

private lemma impossible {Q : ℕ} (size : N = Q+Q+(Q+Q)) (even : 2 ∣ Q)
    (f : ZMod N → ZMod 2)
    (ac : corr f 1 = corr f (1+((Q+Q : ℕ) : ZMod N)))
    (ones : ∀ x, f x + f (x+((Q+Q : ℕ) : ZMod N)) +
      (f (x+(Q:ZMod N)) + f (x+Q+((Q+Q : ℕ) : ZMod N))) = 1) : False := by
  let M : ℕ := Q+Q
  let v (x : ZMod N) := f x + f (x+(M:ZMod N))
  have anti (x : ZMod N) : v (x+Q)=v x+1 := by
    have e : v x+v (x+Q)=1 := ones x
    rw [← e,← add_assoc,cancel,zero_add]
  have vanish : (∑ x : ZMod N, f x * v (x+1)) = 0 := by
    unfold v
    simp only [mul_add,sum_add_distrib,add_assoc]
    change corr f 1 + corr f (1+((Q+Q : ℕ) : ZMod N)) = 0
    rw [ac,cancel]
  have cyc : (M : ZMod N)+M=0 := by
    rw [← Nat.cast_add,show M+M=N by exact size.symm,ZMod.natCast_self]
  have per (x : ZMod N) : v (x+M)=v x := by
    unfold v
    rw [add_assoc,cyc,add_zero,add_comm]
  have h : (∑ i ∈ range M, v i * v (↑i+1)) = 0 := by
    rw [← vanish,sum_cast]
    conv => rhs; arg 1; arg 1; rw [size]
    conv => rhs; rw [sum_range_add,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_add,add_comm (M:ZMod N),show (i:ZMod N)+M+1=i+1+M by abel,per]
    exact add_mul _ _ _
  unfold M at h
  rw [sum_range_add,← sum_add_distrib] at h
  have eq (i : ℕ) : v i * v (↑i+1) + v (↑(Q+i:ℕ)) * v (↑(Q+i:ℕ)+1) =
      1 + (v i + v (↑i+1)) := by
    rw [Nat.cast_add,add_comm (Q:ZMod N),show (i:ZMod N)+Q+1=i+1+Q by abel,anti,anti]
    calc
      _ = v i*v (↑i+1) + v i*v (↑i+1) + (1+(v i+v (↑i+1))) := by ring
      _ = _ := by rw [cancel,zero_add]
  simp only [eq,sum_add_distrib] at h
  have e : (Q : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff Q 2).mpr even
  have endp : v (Q:ZMod N) = v 0 + 1 := by simpa using anti 0
  have hh : (∑ i ∈ range Q, (1 : ZMod 2)) + (∑ i ∈ range Q, (v i+v (↑i+1))) = 0 := by
    simpa only [sum_add_distrib] using h
  rw [tel,sum_const,card_range,nsmul_eq_mul,e,zero_mul,zero_add,endp,
    ← add_assoc,cancel,zero_add] at hh
  exact one_ne_zero hh


private lemma forced {Q k : ℕ} (size : N = Q+Q+(Q+Q)) (even : 2 ∣ Q)
    (power : Q=2^k) (f : ZMod N → ZMod 2)
    (ac : ∀ s, corr f s = corr f (s+((Q+Q : ℕ) : ZMod N))) :
    ∀ x, f x + f (x+((Q+Q : ℕ) : ZMod N)) +
      (f (x+(Q:ZMod N)) + f (x+Q+((Q+Q : ℕ) : ZMod N))) = 0 := by
  let M := Q+Q
  have pm : M=2^(k+1) := by rw [pow_succ,mul_two,← power]
  have pn : N=2^(k+2) := by rw [pow_succ,mul_two,← pm]; exact size
  have vanish : diff^[N] f = 0 := by
    funext x
    have e := jump f (k+2) x
    rw [← pn,ZMod.natCast_self,add_zero,cancel] at e
    exact e
  suffices hh : ∀ d : ℕ, ∀ h : ZMod N → ZMod 2, diff^[d] h = 0 →
      (∀ s, corr h s = corr h (s+(M:ZMod N))) → diff^[Q+M] h = 0 by
    intro x
    have e := congrFun (hh N f vanish ac) x
    rw [Function.iterate_add_apply,power,pm,jump,jump,jump,← power,← pm] at e
    exact e
  intro d
  induction d with
  | zero =>
    intro h hz _
    change h=0 at hz
    subst h
    exact Function.iterate_fixed (show diff (0 : ZMod N → ZMod 2) = 0 by
      funext x; simp [diff]) _
  | succ d ih =>
    intro h hz hi
    have hd : diff (diff^[Q+M] h) = 0 := by
      rw [← Function.iterate_succ_apply' diff, Function.iterate_succ_apply]
      apply ih _ (by rwa [← Function.iterate_succ_apply diff])
      intro s
      rw [corr_diff,corr_diff,hi (s+1),hi (s-1),
        show s+1+M=s+M+1 by abel,show s-1+M=s+M-1 by abel]
    let w := diff^[Q+M] h
    have constant (x : ZMod N) : w x = w 0 := by
      have step (i : ℕ) : w i = w 0 := by
        induction i with
        | zero => simp
        | succ i e =>
          have eq : w i + w (↑i+1) = 0 := congrFun hd i
          rw [Nat.cast_succ,← e]
          exact add_left_cancel (eq.trans (cancel (w i)).symm)
      simpa using step x.val
    by_cases hw : w 0 = 0
    · exact funext (fun x => (constant x).trans hw)
    have one : w 0 = 1 := by
      have all : ∀ i : ZMod 2, i ≠ 0 → i = 1 := by decide
      exact all _ hw
    exfalso
    apply impossible size even h (hi 1)
    intro x
    have e : diff^[Q+M] h x = 1 := (constant x).trans one
    rw [Function.iterate_add_apply,power,pm,jump,jump,jump,← power,← pm] at e
    exact e


private def bit (S : Finset (ZMod N)) (x : ZMod N) : ZMod 2 := if x ∈ S then 1 else 0

private lemma corr_bit (S : Finset (ZMod N)) (s : ZMod N) :
    corr (bit S) s = (nu S s : ZMod 2) := by
  let T := univ.filter (fun x : ZMod N => x ∈ S ∧ x+s ∈ S)
  have hc : T.card = nu S s := by
    refine card_bij' (fun x _ => (x+s,x)) (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨_,ha,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,by simp⟩
    · rintro ⟨a,b⟩ hp
      obtain ⟨hs,e⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hs
      change s=a-b at e
      exact mem_filter.mpr ⟨mem_univ _,hb,by rw [e,show b+(a-b)=a by abel]; exact ha⟩
    · intro x _
      rfl
    · rintro ⟨a,b⟩ hp
      have e : s=a-b := (mem_filter.mp hp).2
      simp only [e,show b+(a-b)=a by abel]
  rw [← hc,← sum_boole]
  unfold corr
  apply sum_congr rfl
  intro i _
  by_cases a : i ∈ S <;> by_cases b : i+s ∈ S <;> simp [bit,a,b]

private lemma shiftPair {Q : ℕ} (size : N = Q+Q+(Q+Q))
    (S : Finset (ZMod N)) (half : nu S ((N/2:ℕ) : ZMod N) = 0)
    (hz : ∀ x, bit S x + bit S (x+((Q+Q : ℕ) : ZMod N)) +
      (bit S (x+(Q:ZMod N)) + bit S (x+Q+((Q+Q:ℕ) : ZMod N))) = 0)
    (x : ZMod N) (hx : x ∈ S) :
    ∃ b : ZMod N, b ∈ S ∧ b+Q ∈ S ∧ (b=x ∨ b+Q=x) := by
  by_cases h : x+Q ∈ S
  · exact ⟨x,hx,h,.inl rfl⟩
  have ha : x+((Q+Q : ℕ) : ZMod N) ∉ S := by
    intro hm
    have pos : 0 < nu S ((N/2:ℕ) : ZMod N) := by
      apply card_pos.mpr
      refine ⟨(x+((Q+Q : ℕ) : ZMod N),x), mem_filter.mpr ⟨mem_product.mpr ⟨hm,hx⟩,?_⟩⟩
      rw [show N/2=Q+Q by omega]
      simp
    omega
  have hf : x+Q+((Q+Q:ℕ) : ZMod N) ∈ S := by
    by_contra he
    have e := hz x
    simp only [bit,if_pos hx,if_neg ha,if_neg h,if_neg he,add_zero] at e
    exact one_ne_zero e
  have eq : x+Q+((Q+Q:ℕ) : ZMod N)+Q=x := by
    have h0 : ((Q+Q+(Q+Q):ℕ) : ZMod N)=0 := by rw [← size,ZMod.natCast_self]
    rw [show x+Q+((Q+Q:ℕ) : ZMod N)+Q=x+((Q+Q+(Q+Q):ℕ) : ZMod N) by
      simp only [Nat.cast_add]; abel,h0,add_zero]
  exact ⟨_,hf,by rwa [eq],.inr eq⟩


theorem exclude (N m : ℕ) [NeZero N] (hm : N=2^m) (hm4 : 4 ≤ m)
    (S : Finset (ZMod N)) (he : 2 ∣ S.card)
    (units : ∀ y : ZMod N, y.val%2=1 → nu S y=1)
    (half : nu S ((N/2:ℕ) : ZMod N)=0)
    (per : ∀ y : ZMod N, y≠0 → y≠((N/2:ℕ) : ZMod N) →
      nu S y=nu S (y+((N/2:ℕ) : ZMod N))) : False := by
  let Q := 2^(m-2)
  have size : N=Q+Q+(Q+Q) := by
    calc
      N = 2^(m-2)*2^2 := by rw [← pow_add,show m-2+2=m by omega,← hm]
      _ = _ := by unfold Q; ring
  have pos : 0 < Q := by unfold Q; positivity
  have even : 2 ∣ Q := pow_dvd_pow 2 (by omega : 1 ≤ m-2)
  have div : 2 ∣ N := by omega
  have cyc : ((N/2:ℕ) : ZMod N)+((N/2:ℕ) : ZMod N)=0 := by
    rw [← Nat.cast_add,show N/2+N/2=N by omega,ZMod.natCast_self]
  have ac (s : ZMod N) : corr (bit S) s = corr (bit S) (s+((Q+Q:ℕ) : ZMod N)) := by
    rw [corr_bit,corr_bit,show Q+Q=N/2 by omega]
    have zero : (nu S 0 : ZMod 2) = 0 := by
      rw [OMA.R_arxiv_1804_06328_R1.nu_zero_eq]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr he
    by_cases h : s=0
    · rw [h,zero_add,half,zero,Nat.cast_zero]
    by_cases h' : s=((N/2:ℕ) : ZMod N)
    · rw [h',cyc,half,zero,Nat.cast_zero]
    rw [per s h h']
  have hz := forced size even (show Q=2^(m-2) by rfl) (bit S) ac
  let π := ZMod.castHom div (ZMod 2)
  have piQ : π (Q:ZMod N) = 0 := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr even
  have start (x : ZMod N) (hx : x ∈ S) :
      ∃ b : ZMod N, b ∈ S ∧ b+Q ∈ S ∧ π b = π x := by
    obtain ⟨b,hb,hbq,e⟩ := shiftPair size S half hz x hx
    refine ⟨b,hb,hbq,?_⟩
    rcases e with e|e
    · rw [e]
    · rw [← e,map_add,piQ,add_zero]
  have one : (1:ZMod N).val%2=1 := by
    have e := ZMod.val_natCast_of_lt (by omega : 1 < N)
    rw [Nat.cast_one] at e
    rw [e]
  have non : 0 < nu S 1 := by rw [units 1 one]; decide
  obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp non
  have exy : 1=x-y := (mem_filter.mp hxy).2
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
  obtain ⟨a,ha,haq,ea⟩ := start x hx
  obtain ⟨b,hb,hbq,eb⟩ := start y hy
  have odd : (a-b).val%2=1 := by
    have e : ((a-b).val : ZMod 2) = 1 := by
      rw [← map_natCast π,ZMod.natCast_zmod_val,map_sub,ea,eb,← map_sub,← exy,map_one]
    have eq := congrArg ZMod.val e
    simpa only [ZMod.val_natCast, show (1 : ZMod 2).val = 1 by decide] using eq
  obtain ⟨p,hp⟩ := card_eq_one.mp (units (a-b) odd)
  have same (u v : ZMod N) (hu : u ∈ S) (hv : v ∈ S) (eq : a-b=u-v) : (u,v)=p := by
    apply mem_singleton.mp
    rw [← hp]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,eq⟩
  have eq := (same _ _ haq hbq (by abel)).trans (same _ _ ha hb rfl).symm
  have qz : (Q : ZMod N) = 0 := add_left_cancel ((Prod.mk.inj eq).1.trans (add_zero a).symm)
  have e := ZMod.val_natCast_of_lt (by omega : Q<N)
  rw [qz,ZMod.val_zero] at e
  omega

end BinaryCycle

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1.H1 := BinaryCycle.exclude
