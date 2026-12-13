import OneYTruth.ACA.Raw
import OneYTruth.ACA.GeoCollect

namespace OneY.PairPTO.ACA
structure RawModel {N : Type} [LinearOrder N] [Zero N] (W : Nat → N → N → Prop)
    extends Raw W where
  M : Geo.Model N
  z : toRaw.zero = 0
  s : toRaw.S = M.S
  p : toRaw.pair = M.pair
  less : W lessIndex = (· < ·)
  run_def : ∀ c, Geo.Bin M (toRaw.run c)
  relation : ∀ i, Geo.Bin M (W i)
  fl : toRaw.left = M.left
  fr : toRaw.right = M.right
  get : ∀ x i, toRaw.lookup (toRaw.pair x i) = M.atIndex x i
end OneY.PairPTO.ACA
