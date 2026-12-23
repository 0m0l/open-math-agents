import OMAStatements.S_mo_211735
open OMA.S_mo_211735 Finsupp

-- Forward: S is the set of frequencies whose unit single lies in V; simp computes the relevant diagonal and product.
-- Backward: diagonal and product are sums of singles supported in S, so they lie in Finsupp.supported.
theorem OMA.solution : type_of% @OMA.S_mo_211735.main := by
  refine fun V => ⟨fun ⟨hd, hp⟩ => ⟨{i | single i 1 ∈ V}, fun a ha b hb => by simpa [product, -single_mul] using hp _ ha _ hb,
    fun f => ⟨fun hf i hi => by simpa [diagonal, single_apply, apply_ite (single _), hi, -single_mul] using hd f hf (single i (f i)⁻¹),
      fun hs => f.sum_single ▸ V.sum_mem fun c hc => by simpa using V.smul_mem (f c) (hs c (mem_support_iff.1 hc))⟩⟩, fun ⟨S, hs, hV⟩ => ?_⟩
  have G f (hf : f ∈ V) i (hi : i ∈ f.support) : i ∈ S := (hV f).1 hf i (mem_support_iff.1 hi)
  have H f (h : f ∈ supported ℂ ℂ S) : f ∈ V := (hV f).2 fun k hk => h (mem_support_iff.2 hk)
  exact ⟨fun f hf g => H _ (sum_mem fun i hi => single_mem_supported ℂ _ (G f hf i hi)),
    fun f hf g hg => H _ (sum_mem fun i hi => sum_mem fun j hj => single_mem_supported ℂ _ (hs _ (G f hf i hi) _ (G g hg j hj)))⟩
