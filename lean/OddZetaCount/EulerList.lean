import OddZetaCount.EulerBlockMid
import OddZetaCount.EulerBlockEnd

/-!
# Evaluation of an arbitrary natural-number product over the interpolation primes

The proof uses the same 25 verified blocks for all four integer products.
The remaining seven blocks are empty since their least entry exceeds 100000.
-/

set_option autoImplicit false
namespace OddZetaCount.PriceCubic

open Finset

private def blockValue (f : ℕ → ℕ) (L : List ℕ) : ℕ := (L.map f).prod

private theorem chunk_eq (f : ℕ → ℕ) {n : ℕ} {L : List ℕ}
    (he : collectBlock 12 n = L) :
    extraTree f 12 n = blockValue f L := by
  rw [collectBlock_product, he, blockValue]

private theorem empty_chunk (f : ℕ → ℕ) {n : ℕ} (h : 100001 ≤ n) :
    extraTree f 12 n = 1 := by
  rw [collectBlock_product, collectBlock_empty n 12 h, List.map_nil, List.prod_nil]

def listedProduct (f : ℕ → ℕ) : ℕ :=
  (((((blockValue f primesBlock00 * blockValue f primesBlock01) * (blockValue f primesBlock02 * blockValue f primesBlock03)) *
        ((blockValue f primesBlock04 * blockValue f primesBlock05) * (blockValue f primesBlock06 * blockValue f primesBlock07))) *
      (((blockValue f primesBlock08 * blockValue f primesBlock09) * (blockValue f primesBlock10 * blockValue f primesBlock11)) *
        ((blockValue f primesBlock12 * blockValue f primesBlock13) * (blockValue f primesBlock14 * blockValue f primesBlock15)))) *
    ((((blockValue f primesBlock16 * blockValue f primesBlock17) * (blockValue f primesBlock18 * blockValue f primesBlock19)) *
        ((blockValue f primesBlock20 * blockValue f primesBlock21) * (blockValue f primesBlock22 * blockValue f primesBlock23))) *
      (((blockValue f primesBlock24 * 1) * (1 * 1)) *
        ((1 * 1) * (1 * 1)))))

set_option maxHeartbeats 3000000 in
theorem listedProduct_eq (f : ℕ → ℕ) :
    (∏ p ∈ extraPrimes, f p) = listedProduct f := by
  rw [← extraTree_prod]
  change (((((extraTree f 12 0 * extraTree f 12 4096) * (extraTree f 12 8192 * extraTree f 12 12288)) *
        ((extraTree f 12 16384 * extraTree f 12 20480) * (extraTree f 12 24576 * extraTree f 12 28672))) *
      (((extraTree f 12 32768 * extraTree f 12 36864) * (extraTree f 12 40960 * extraTree f 12 45056)) *
        ((extraTree f 12 49152 * extraTree f 12 53248) * (extraTree f 12 57344 * extraTree f 12 61440)))) *
    ((((extraTree f 12 65536 * extraTree f 12 69632) * (extraTree f 12 73728 * extraTree f 12 77824)) *
        ((extraTree f 12 81920 * extraTree f 12 86016) * (extraTree f 12 90112 * extraTree f 12 94208))) *
      (((extraTree f 12 98304 * extraTree f 12 102400) * (extraTree f 12 106496 * extraTree f 12 110592)) *
        ((extraTree f 12 114688 * extraTree f 12 118784) * (extraTree f 12 122880 * extraTree f 12 126976))))) = _
  simp only [listedProduct,
    chunk_eq f primesBlock00_eq,
    chunk_eq f primesBlock01_eq,
    chunk_eq f primesBlock02_eq,
    chunk_eq f primesBlock03_eq,
    chunk_eq f primesBlock04_eq,
    chunk_eq f primesBlock05_eq,
    chunk_eq f primesBlock06_eq,
    chunk_eq f primesBlock07_eq,
    chunk_eq f primesBlock08_eq,
    chunk_eq f primesBlock09_eq,
    chunk_eq f primesBlock10_eq,
    chunk_eq f primesBlock11_eq,
    chunk_eq f primesBlock12_eq,
    chunk_eq f primesBlock13_eq,
    chunk_eq f primesBlock14_eq,
    chunk_eq f primesBlock15_eq,
    chunk_eq f primesBlock16_eq,
    chunk_eq f primesBlock17_eq,
    chunk_eq f primesBlock18_eq,
    chunk_eq f primesBlock19_eq,
    chunk_eq f primesBlock20_eq,
    chunk_eq f primesBlock21_eq,
    chunk_eq f primesBlock22_eq,
    chunk_eq f primesBlock23_eq,
    chunk_eq f primesBlock24_eq,
    empty_chunk f (n := 102400) (by decide),
    empty_chunk f (n := 106496) (by decide),
    empty_chunk f (n := 110592) (by decide),
    empty_chunk f (n := 114688) (by decide),
    empty_chunk f (n := 118784) (by decide),
    empty_chunk f (n := 122880) (by decide),
    empty_chunk f (n := 126976) (by decide)]

end OddZetaCount.PriceCubic
