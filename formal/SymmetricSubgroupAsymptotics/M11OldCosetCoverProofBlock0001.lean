import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0000

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover
open FinitePresentationCosetLink
theorem link000256 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact symm link000255
theorem link000257 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] := by
  exact right link000256 [(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)]
theorem link000258 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000257
theorem link000259 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact right link000258 [(1, false)]
theorem link000260 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact right link000259 [(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)]
theorem link000261 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact reduce_endpoints link000260
theorem link000262 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact trans link000261 link000253
theorem link000263 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] := by
  exact symm link000262
theorem link000264 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false),(0, true)] := by
  exact right link000263 [(0, true)]
theorem link000265 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000264
theorem link000266 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000228 [(1, false)]
theorem link000267 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000266
theorem link000268 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link000267 [(0, false)]
theorem link000269 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000268
theorem link000270 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact right link000269 [(1, false)]
theorem link000271 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact trans link000270 link000072
theorem link000272 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000271 [(1, false)]
theorem link000273 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000272
theorem link000274 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(0, false)] := by
  exact right link000273 [(0, false)]
theorem link000275 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true)] := by
  exact reduce_endpoints link000274
theorem link000276 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(1, false)] := by
  exact right link000275 [(1, false)]
theorem link000277 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true)] := by
  exact reduce_endpoints link000276
theorem link000278 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, false)] := by
  exact right link000277 [(1, false)]
theorem link000279 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [] := by
  exact reduce_endpoints link000278
theorem link000280 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(0, false)] := by
  exact right link000279 [(0, false)]
theorem link000281 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(0, true)] := by
  exact trans link000280 link000010
theorem link000282 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(0, true),(1, false)] := by
  exact right link000281 [(1, false)]
theorem link000283 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true)] := by
  exact trans link000282 link000023
theorem link000284 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(1, true),(1, false)] := by
  exact right link000283 [(1, false)]
theorem link000285 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true)] := by
  exact reduce_endpoints link000284
theorem link000286 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, false)] := by
  exact right link000285 [(0, false)]
theorem link000287 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true)] := by
  exact trans link000286 link000030
theorem link000288 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, false)] := by
  exact right link000287 [(1, false)]
theorem link000289 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false)] := by
  exact right link000288 [(1, false)]
theorem link000290 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, false)] := by
  exact right link000289 [(0, false)]
theorem link000291 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact trans link000290 link000096
theorem link000292 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact right link000291 [(1, false)]
theorem link000293 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact right link000292 [(1, false)]
theorem link000294 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false)] := by
  exact symm link000293
theorem link000295 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] := by
  exact right link000294 [(0, false)]
theorem link000296 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] relation3
theorem link000297 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact symm link000296
theorem link000298 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(1, true),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] := by
  exact right link000297 [(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)]
theorem link000299 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000298
theorem link000300 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact trans link000295 link000299
theorem link000301 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false)] := by
  exact symm link000300
theorem link000302 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, false),(0, true)] := by
  exact right link000301 [(0, true)]
theorem link000303 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000302
theorem link000304 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000305 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000304 [(0, false)]
theorem link000306 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000305
theorem link000307 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)] relation0
theorem link000308 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link000307
theorem link000309 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000308 [(0, false)]
theorem link000310 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000309
theorem link000311 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000312 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link000311 [(0, false)]
theorem link000313 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000312
theorem link000314 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false)] relation0
theorem link000315 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link000314
theorem link000316 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000315 [(0, false)]
theorem link000317 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000316
theorem link000318 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000319 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000318 [(1, false)]
theorem link000320 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000319
theorem link000321 : Link H generators [(0, false),(1, true)] [(0, true),(1, true)] := by
  exact right link000010 [(1, true)]
theorem link000322 : Link H generators [(0, false),(1, true)] [] := by
  exact trans link000321 link000003
theorem link000323 : Link H generators [(0, false),(1, true),(0, false)] [(0, false)] := by
  exact right link000322 [(0, false)]
theorem link000324 : Link H generators [(0, false),(1, true),(0, false)] [(0, true)] := by
  exact trans link000323 link000010
theorem link000325 : Link H generators [(0, false),(1, true),(0, false),(1, true)] [(0, true),(1, true)] := by
  exact right link000324 [(1, true)]
theorem link000326 : Link H generators [(0, false),(1, true),(0, false),(1, true)] [] := by
  exact trans link000325 link000003
theorem link000327 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false)] [(0, false)] := by
  exact right link000326 [(0, false)]
theorem link000328 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false)] [(0, true)] := by
  exact trans link000327 link000010
theorem link000329 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false)] [(0, true),(1, false)] := by
  exact right link000328 [(1, false)]
theorem link000330 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true)] := by
  exact trans link000329 link000023
theorem link000331 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, false)] := by
  exact right link000330 [(0, false)]
theorem link000332 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true)] := by
  exact trans link000331 link000037
theorem link000333 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact right link000332 [(1, true)]
theorem link000334 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, false)] := by
  exact right link000333 [(0, false)]
theorem link000335 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact trans link000334 link000103
theorem link000336 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link000335 [(1, false)]
theorem link000337 : Link H generators [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact right link000336 [(1, false)]
theorem link000338 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] relation4
theorem link000339 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(0, false)] := by
  exact reduce_endpoints link000338
theorem link000340 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact right link000339 [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)]
theorem link000341 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000340
theorem link000342 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false)] := by
  exact right link000341 [(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false)]
theorem link000343 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false)] := by
  exact reduce_endpoints link000342
theorem link000344 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact trans link000343 link000337
theorem link000345 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact symm link000344
theorem link000346 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000345 [(0, false)]
theorem link000347 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000346
theorem link000348 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000314 [(1, true)]
theorem link000349 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000348
theorem link000350 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact right link000349 [(0, true)]
theorem link000351 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true)] := by
  exact trans link000350 link000079
theorem link000352 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000351 [(1, false)]
theorem link000353 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true)] := by
  exact reduce_endpoints link000352
theorem link000354 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(0, true)] := by
  exact right link000353 [(0, true)]
theorem link000355 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true)] := by
  exact trans link000354 link000027
theorem link000356 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, false)] := by
  exact right link000355 [(1, false)]
theorem link000357 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [] := by
  exact reduce_endpoints link000356
theorem link000358 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(0, true)] := by
  exact right link000357 [(0, true)]
theorem link000359 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(0, true),(1, true)] := by
  exact right link000358 [(1, true)]
theorem link000360 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [] := by
  exact trans link000359 link000003
theorem link000361 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(0, true)] := by
  exact right link000360 [(0, true)]
theorem link000362 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(0, true),(1, true)] := by
  exact right link000361 [(1, true)]
theorem link000363 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [] := by
  exact trans link000362 link000003
theorem link000364 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(0, true)] := by
  exact right link000363 [(0, true)]
theorem link000365 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(0, true),(1, false)] := by
  exact right link000364 [(1, false)]
theorem link000366 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true)] := by
  exact trans link000365 link000023
theorem link000367 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true)] := by
  exact right link000366 [(0, true)]
theorem link000368 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact right link000367 [(1, true)]
theorem link000369 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact right link000368 [(0, true)]
theorem link000370 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact right link000369 [(1, true)]
theorem link000371 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact right link000370 [(1, true)]
theorem link000372 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact trans link000371 link000193
theorem link000373 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation4
theorem link000374 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact symm link000373
theorem link000375 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact right link000374 [(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)]
theorem link000376 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000375
theorem link000377 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false)] := by
  exact right link000376 [(1, true),(0, false),(1, true),(0, false),(1, false),(0, false)]
theorem link000378 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000377
theorem link000379 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact right link000378 [(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)]
theorem link000380 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] := by
  exact reduce_endpoints link000379
theorem link000381 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact trans link000380 link000372
theorem link000382 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] := by
  exact symm link000381
theorem link000383 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false),(0, true)] := by
  exact right link000382 [(0, true)]
theorem link000384 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000383
theorem link000385 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000386 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link000385 [(0, false)]
theorem link000387 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000386
theorem link000388 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] relation0
theorem link000389 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link000388
theorem link000390 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000389 [(0, false)]
theorem link000391 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000390
theorem link000392 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000393 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000392 [(0, false)]
theorem link000394 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000393
theorem link000395 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true)] relation0
theorem link000396 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link000395
theorem link000397 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000396 [(0, false)]
theorem link000398 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000397
theorem link000399 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000400 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link000399 [(0, false)]
theorem link000401 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000400
theorem link000402 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false)] relation0
theorem link000403 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link000402
theorem link000404 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000403 [(0, false)]
theorem link000405 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000404
theorem link000406 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000407 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link000406 [(0, false)]
theorem link000408 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000407
theorem link000409 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link000410 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link000409
theorem link000411 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000410 [(0, false)]
theorem link000412 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000411
theorem link000413 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000414 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000413 [(0, false)]
theorem link000415 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000414
theorem link000416 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] relation0
theorem link000417 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link000416
theorem link000418 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000417 [(0, false)]
theorem link000419 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000418
theorem link000420 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000421 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link000420 [(0, false)]
theorem link000422 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000421
theorem link000423 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation0
theorem link000424 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link000423
theorem link000425 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000424 [(0, false)]
theorem link000426 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000425
theorem link000427 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000428 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000427 [(0, false)]
theorem link000429 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000428
theorem link000430 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] relation0
theorem link000431 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link000430
theorem link000432 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000431 [(0, false)]
theorem link000433 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000432
theorem link000434 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000435 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link000434 [(0, false)]
theorem link000436 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000435
theorem link000437 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] relation0
theorem link000438 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link000437
theorem link000439 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000438 [(0, false)]
theorem link000440 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000439
theorem link000441 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000442 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000441 [(0, false)]
theorem link000443 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000442
theorem link000444 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] relation0
theorem link000445 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link000444
theorem link000446 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000445 [(0, false)]
theorem link000447 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000446
theorem link000448 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000449 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link000448 [(0, false)]
theorem link000450 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000449
theorem link000451 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation0
theorem link000452 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link000451
theorem link000453 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000452 [(0, false)]
theorem link000454 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000453
theorem link000455 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000456 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, false)] := by
  exact right link000455 [(0, false)]
theorem link000457 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000456
theorem link000458 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] relation0
theorem link000459 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true)] := by
  exact symm link000458
theorem link000460 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000459 [(0, false)]
theorem link000461 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000460
theorem link000462 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000463 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000462 [(0, false)]
theorem link000464 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000463
theorem link000465 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] relation0
theorem link000466 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link000465
theorem link000467 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000466 [(0, false)]
theorem link000468 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000467
theorem link000469 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000470 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link000469 [(0, false)]
theorem link000471 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000470
theorem link000472 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation0
theorem link000473 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link000472
theorem link000474 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000473 [(0, false)]
theorem link000475 : Link H generators [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000474
theorem link000476 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000477 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000476 [(1, false)]
theorem link000478 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000477
theorem link000479 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000480 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000479 [(1, true)]
theorem link000481 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000480
theorem link000482 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000483 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000482 [(1, true)]
theorem link000484 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000483
theorem link000485 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link000486 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000485
theorem link000487 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000486
theorem link000488 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000487 [(1, false),(1, false),(1, false),(1, false)]
theorem link000489 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000488
theorem link000490 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000489 [(1, true),(1, true)]
theorem link000491 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000490
theorem link000492 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000491
theorem link000493 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000492 [(1, true)]
theorem link000494 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000493
theorem link000495 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000496 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000495 [(1, true)]
theorem link000497 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000496
theorem link000498 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000499 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000498 [(1, true)]
theorem link000500 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000499
theorem link000501 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link000502 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000501
theorem link000503 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000502
theorem link000504 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000503 [(1, false),(1, false),(1, false),(1, false)]
theorem link000505 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000504
theorem link000506 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000505 [(1, true),(1, true)]
theorem link000507 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000506
theorem link000508 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000507
theorem link000509 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000508 [(1, true)]
theorem link000510 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000509
theorem link000511 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)

end SymmetricSubgroupAsymptotics.M11OldCosetCover
