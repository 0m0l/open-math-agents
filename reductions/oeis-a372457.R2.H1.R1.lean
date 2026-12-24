import OMAReductions.R_oeis_a372457_R2

-- Credit: @kimihiro64
-- Uses ordinarybob's least-root certificate in the parent reduction.
-- Source of the original problem: https://oeis.org/A372457.

namespace OMA.R_oeis_a372457_R2_H1_R1

private def top7 : ℕ := 432816813157241301580106897990728737548946861980500228482917093090445954372774717953522568046148860436603337865377480090017097330974785360825208719434750948288077050656321094818010831846802115394475651879738481936604334568572582164535135408807279706574063412168267830924015362300407074376665624219045227310616244779262237817602746956775270517175458969560805234617691528322127386501293733490202744789331200395250903455007723122726256
private def top13 : ℕ := 177673437596588743038135004049300306954613221211038920480053771776900036206346690296517211959945539874280725025142224850878733637864867275030104411959581229160382984768976826572643176622195469605736734669866083410678125043767888619246381303750020553454356125022253524246350884018144490782926550161687870318286248369042857670228188318797297019162006250165361480194613353936766702425090211137364565612682731421450660730556381773914557682712925844852610588801723959137206654122803827032511400334782296485723662383449658308531126005584206450173156192572109904553563100569493
private def top19 : ℕ := 2270784723375094095939513297449332367516486384819625110806074920779347983515065537345919473347935100058657769636057535925018612521678869221476540574877978088241193361139547844775785362683807967661104455059872082275977188333800647570341487796301192106062208451807865904325597225523342867717606692014293284963428199298067564807834521046645404899457345527142084634144101753594037593394296110627154933035424020965068719946738175343055030950716590710546207528651331460919030896736346342749499024318230468749923954917632458434880608332731951423967857674188640266222213923568902486947435493003017418951000713794994129533532848919492632528602815630487257821408419

private def leastSample (p root e : ℕ) : ℕ :=
  let m := p^e
  let r := root % m
  min r (m-1-r)

private def check (e : ℕ) : Prop :=
  leastSample 7 top7 e ≤ leastSample 13 top13 e ∧
    leastSample 7 top7 e ≤ leastSample 19 top19 e

private instance checkDecidable (e : ℕ) : Decidable (check e) := by
  unfold check
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checkedBlock (b : Fin 6) :
    ∀ i : Fin 64, check (129 + 64*b.val + i.val) := by
  fin_cases b <;> decide +kernel

private theorem checked (e : ℕ) (hlo : 128 < e) (hhi : e ≤ 512) : check e := by
  let b : Fin 6 := ⟨(e-129)/64, by omega⟩
  let i : Fin 64 := ⟨(e-129)%64, Nat.mod_lt _ (by decide)⟩
  have h : 129 + 64*b.val + i.val = e := by dsimp [b,i]; omega
  exact h ▸ checkedBlock b i

private theorem root7 : 7^512 ∣ top7^2+top7+1 ∧ ¬ 7 ∣ 2*top7+1 := by decide +kernel

private theorem root13 : 13^512 ∣ top13^2+top13+1 ∧ ¬ 13 ∣ 2*top13+1 := by decide +kernel

private theorem root19 : 19^512 ∣ top19^2+top19+1 ∧ ¬ 19 ∣ 2*top19+1 := by decide +kernel

private theorem correct {p root e : ℕ} (hp : p.Prime)
    (he : 0 < e) (hcap : e ≤ 512) (hr : p^512 ∣ root^2+root+1)
    (hs : ¬ p ∣ 2*root+1) :
    sInf {k : ℕ | p^e ∣ k^2+k+1} = leastSample p root e := by
  have h := OMA.R_oeis_a372457_R2.reduced_root_least hp he hcap hr hs
  change IsLeast {k : ℕ | p^e ∣ k^2+k+1} (leastSample p root e) at h
  exact (isLeast_csInf ⟨_,h.1⟩).unique h

/-- The remaining comparison with base 13 after the certified range. -/
def H1 : Prop :=
  ∀ e : ℕ, 512 < e → sInf {k : ℕ | 7^e ∣ k^2+k+1} ≤
    sInf {k : ℕ | 13^e ∣ k^2+k+1}

/-- The remaining comparison with base 19 after the certified range. -/
def H2 : Prop :=
  ∀ e : ℕ, 512 < e → sInf {k : ℕ | 7^e ∣ k^2+k+1} ≤
    sInf {k : ℕ | 19^e ∣ k^2+k+1}

theorem main : H1 → H2 → OMA.R_oeis_a372457_R2.H1 := by
  intro h13 h19 e p hlo hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  by_cases hhi : e ≤ 512
  · have hpos : 0 < e := by omega
    have he : e ≤ 512 := by omega
    have hd := checked e hlo hhi
    rw [correct (p := 7) (by decide) hpos he root7.1 root7.2]
    rcases hp with rfl | rfl
    · rw [correct (p := 13) (by decide) hpos he root13.1 root13.2]
      exact hd.1
    · rw [correct (p := 19) (by decide) hpos he root19.1 root19.2]
      exact hd.2
  · rcases hp with rfl | rfl
    · exact h13 e (by omega)
    · exact h19 e (by omega)

end OMA.R_oeis_a372457_R2_H1_R1
