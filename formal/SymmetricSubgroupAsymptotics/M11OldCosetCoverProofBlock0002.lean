import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0001

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover
open FinitePresentationCosetLink
theorem link000512 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000511 [(1, false)]
theorem link000513 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000512
theorem link000514 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000515 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000514 [(1, true)]
theorem link000516 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000515
theorem link000517 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000518 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000517 [(1, true)]
theorem link000519 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000518
theorem link000520 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link000521 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000520
theorem link000522 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000521
theorem link000523 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000522 [(1, false),(1, false),(1, false),(1, false)]
theorem link000524 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000523
theorem link000525 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000524 [(1, true),(1, true)]
theorem link000526 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000525
theorem link000527 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000526
theorem link000528 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000527 [(1, true)]
theorem link000529 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000528
theorem link000530 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000531 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000530 [(1, false)]
theorem link000532 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000531
theorem link000533 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000534 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000533 [(1, true)]
theorem link000535 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000534
theorem link000536 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000537 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000536 [(1, true)]
theorem link000538 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000537
theorem link000539 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link000540 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000539
theorem link000541 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000540
theorem link000542 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000541 [(1, false),(1, false),(1, false),(1, false)]
theorem link000543 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000542
theorem link000544 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000543 [(1, true),(1, true)]
theorem link000545 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000544
theorem link000546 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000545
theorem link000547 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000546 [(1, true)]
theorem link000548 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000547
theorem link000549 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000550 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link000549 [(0, false)]
theorem link000551 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000550
theorem link000552 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] relation0
theorem link000553 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact symm link000552
theorem link000554 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(0, false)] := by
  exact right link000553 [(0, false)]
theorem link000555 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000554
theorem link000556 : Link H generators [(1, false),(0, false)] [(0, true),(0, false)] := by
  exact right link000006 [(0, false)]
theorem link000557 : Link H generators [(1, false),(0, false)] [] := by
  exact reduce_endpoints link000556
theorem link000558 : Link H generators [(1, false),(0, false),(1, false)] [(1, false)] := by
  exact right link000557 [(1, false)]
theorem link000559 : Link H generators [(1, false),(0, false),(1, false)] [(0, true)] := by
  exact trans link000558 link000006
theorem link000560 : Link H generators [(1, false),(0, false),(1, false),(0, false)] [(0, true),(0, false)] := by
  exact right link000559 [(0, false)]
theorem link000561 : Link H generators [(1, false),(0, false),(1, false),(0, false)] [] := by
  exact reduce_endpoints link000560
theorem link000562 : Link H generators [(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true)] := by
  exact right link000561 [(1, true)]
theorem link000563 : Link H generators [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, false)] := by
  exact right link000562 [(0, false)]
theorem link000564 : Link H generators [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, true)] := by
  exact trans link000563 link000030
theorem link000565 : Link H generators [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(0, true),(1, false)] := by
  exact right link000564 [(1, false)]
theorem link000566 : Link H generators [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, false)] := by
  exact right link000565 [(0, false)]
theorem link000567 : Link H generators [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true)] := by
  exact trans link000566 link000089
theorem link000568 : Link H generators [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact right link000567 [(1, false)]
theorem link000569 : Link H generators [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, false)] := by
  exact right link000568 [(0, false)]
theorem link000570 : Link H generators [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact trans link000569 link000405
theorem link000571 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] relation4
theorem link000572 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact reduce_endpoints link000571
theorem link000573 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link000572 [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)]
theorem link000574 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000573
theorem link000575 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact right link000574 [(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)]
theorem link000576 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact reduce_endpoints link000575
theorem link000577 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact trans link000576 link000570
theorem link000578 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact symm link000577
theorem link000579 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000578 [(1, true)]
theorem link000580 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000579
theorem link000581 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000582 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000581 [(1, true)]
theorem link000583 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000582
theorem link000584 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000585 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000584 [(1, true)]
theorem link000586 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000585
theorem link000587 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link000588 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000587
theorem link000589 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000588
theorem link000590 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000589 [(1, false),(1, false),(1, false),(1, false)]
theorem link000591 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000590
theorem link000592 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000591 [(1, true),(1, true)]
theorem link000593 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000592
theorem link000594 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact trans link000593 link000580
theorem link000595 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000594
theorem link000596 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000595 [(1, true)]
theorem link000597 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000596
theorem link000598 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000599 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000598 [(1, false)]
theorem link000600 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000599
theorem link000601 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000602 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000601 [(1, true)]
theorem link000603 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link000602
theorem link000604 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000605 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000604 [(1, true)]
theorem link000606 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000605
theorem link000607 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link000608 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000607
theorem link000609 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000608
theorem link000610 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000609 [(1, false),(1, false),(1, false),(1, false)]
theorem link000611 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000610
theorem link000612 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000611 [(1, true),(1, true)]
theorem link000613 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000612
theorem link000614 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000613
theorem link000615 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000614 [(1, true)]
theorem link000616 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000615
theorem link000617 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000618 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000617 [(1, false)]
theorem link000619 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000618
theorem link000620 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000621 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000620 [(1, true)]
theorem link000622 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000621
theorem link000623 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000624 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000623 [(1, true)]
theorem link000625 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000624
theorem link000626 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link000627 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000626
theorem link000628 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000627
theorem link000629 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000628 [(1, false),(1, false),(1, false),(1, false)]
theorem link000630 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000629
theorem link000631 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000630 [(1, true),(1, true)]
theorem link000632 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000631
theorem link000633 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000632
theorem link000634 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000633 [(1, true)]
theorem link000635 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000634
theorem link000636 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000637 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000636 [(1, false)]
theorem link000638 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000637
theorem link000639 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000640 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link000639 [(0, false)]
theorem link000641 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000640
theorem link000642 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] relation0
theorem link000643 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link000642
theorem link000644 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link000643 [(0, false)]
theorem link000645 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000644
theorem link000646 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000053 [(1, false)]
theorem link000647 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true)] := by
  exact reduce_endpoints link000646
theorem link000648 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(0, true),(0, false)] := by
  exact right link000647 [(0, false)]
theorem link000649 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true)] := by
  exact reduce_endpoints link000648
theorem link000650 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, false)] := by
  exact right link000649 [(1, false)]
theorem link000651 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [] := by
  exact reduce_endpoints link000650
theorem link000652 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(0, false)] := by
  exact right link000651 [(0, false)]
theorem link000653 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(0, true)] := by
  exact trans link000652 link000010
theorem link000654 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(0, true),(1, true)] := by
  exact right link000653 [(1, true)]
theorem link000655 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [] := by
  exact trans link000654 link000003
theorem link000656 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(0, false)] := by
  exact right link000655 [(0, false)]
theorem link000657 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(0, true)] := by
  exact trans link000656 link000010
theorem link000658 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(0, true),(1, false)] := by
  exact right link000657 [(1, false)]
theorem link000659 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true)] := by
  exact trans link000658 link000023
theorem link000660 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, false)] := by
  exact right link000659 [(0, false)]
theorem link000661 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true)] := by
  exact trans link000660 link000037
theorem link000662 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, false)] := by
  exact right link000661 [(1, false)]
theorem link000663 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, false)] := by
  exact right link000662 [(0, false)]
theorem link000664 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact trans link000663 link000110
theorem link000665 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact right link000664 [(1, true)]
theorem link000666 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] := by
  exact right link000665 [(0, false)]
theorem link000667 : Link H generators [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact trans link000666 link000447
theorem link000668 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] relation4
theorem link000669 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact reduce_endpoints link000668
theorem link000670 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact right link000669 [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
theorem link000671 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000670
theorem link000672 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] := by
  exact right link000671 [(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)]
theorem link000673 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] := by
  exact reduce_endpoints link000672
theorem link000674 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact trans link000673 link000667
theorem link000675 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact symm link000674
theorem link000676 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000675 [(1, true)]
theorem link000677 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000676
theorem link000678 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000679 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000678 [(1, true)]
theorem link000680 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000679
theorem link000681 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000682 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000681 [(1, true)]
theorem link000683 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000682
theorem link000684 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link000685 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000684
theorem link000686 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000685
theorem link000687 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000686 [(1, false),(1, false),(1, false),(1, false)]
theorem link000688 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000687
theorem link000689 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000688 [(1, true),(1, true)]
theorem link000690 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000689
theorem link000691 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000690
theorem link000692 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000691 [(1, true)]
theorem link000693 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000692
theorem link000694 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000695 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link000694 [(1, false)]
theorem link000696 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000695
theorem link000697 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000698 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000697 [(1, true)]
theorem link000699 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000698
theorem link000700 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000701 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000700 [(1, true)]
theorem link000702 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000701
theorem link000703 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link000704 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000703
theorem link000705 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000704
theorem link000706 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000705 [(1, false),(1, false),(1, false),(1, false)]
theorem link000707 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000706
theorem link000708 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000707 [(1, true),(1, true)]
theorem link000709 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000708
theorem link000710 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000709
theorem link000711 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000710 [(1, true)]
theorem link000712 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000711
theorem link000713 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000714 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000713 [(1, false)]
theorem link000715 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000714
theorem link000716 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000717 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000716 [(1, true)]
theorem link000718 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000717
theorem link000719 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000720 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000719 [(1, true)]
theorem link000721 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000720
theorem link000722 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link000723 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000722
theorem link000724 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000723
theorem link000725 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000724 [(1, false),(1, false),(1, false),(1, false)]
theorem link000726 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000725
theorem link000727 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000726 [(1, true),(1, true)]
theorem link000728 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000727
theorem link000729 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000728
theorem link000730 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000729 [(1, true)]
theorem link000731 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000730
theorem link000732 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000733 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link000732 [(1, true)]
theorem link000734 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link000733
theorem link000735 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000736 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000735 [(1, true)]
theorem link000737 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000736
theorem link000738 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link000739 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000738
theorem link000740 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000739
theorem link000741 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000740 [(1, false),(1, false),(1, false),(1, false)]
theorem link000742 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link000741
theorem link000743 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000742 [(1, true),(1, true)]
theorem link000744 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link000743
theorem link000745 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact trans link000744 link000677
theorem link000746 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000745
theorem link000747 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000746 [(1, true)]
theorem link000748 : Link H generators [(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000747
theorem link000749 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000750 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link000749 [(1, false)]
theorem link000751 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000750
theorem link000752 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000753 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link000752 [(1, true)]
theorem link000754 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link000753
theorem link000755 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link000756 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link000755 [(1, true)]
theorem link000757 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000756
theorem link000758 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link000759 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000758
theorem link000760 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link000759
theorem link000761 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link000760 [(1, false),(1, false),(1, false),(1, false)]
theorem link000762 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link000761
theorem link000763 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link000762 [(1, true),(1, true)]
theorem link000764 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link000763
theorem link000765 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link000764
theorem link000766 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link000765 [(1, true)]
theorem link000767 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link000766

end SymmetricSubgroupAsymptotics.M11OldCosetCover
