-- Install on the OLD database before the last snapshot. No behavior changes
-- until the guarded INSERT emitted by admin.mjs fence succeeds.
CREATE TABLE IF NOT EXISTS hz_tail(n INTEGER PRIMARY KEY AUTOINCREMENT, id TEXT UNIQUE NOT NULL);
CREATE TRIGGER IF NOT EXISTS hz_record AFTER INSERT ON sub_submissions BEGIN
  INSERT INTO hz_tail(id) VALUES (NEW.id);
END;
CREATE TRIGGER IF NOT EXISTS hz_stop_reservations BEFORE INSERT ON sub_reserve
WHEN EXISTS(SELECT 1 FROM sub_meta WHERE k='hz_fence') BEGIN
  SELECT RAISE(ABORT,'submission writer retired');
END;
CREATE TRIGGER IF NOT EXISTS hz_stop_receipts BEFORE INSERT ON sub_submissions
WHEN EXISTS(SELECT 1 FROM sub_meta WHERE k='hz_fence') BEGIN
  SELECT RAISE(ABORT,'submission writer retired');
END;
-- A late decision or credit update can settle before the fence without
-- moving the receipt head. Track changes to old work separately from arrivals.
INSERT OR IGNORE INTO sub_meta(k,v) VALUES ('hz_queue_revision','0');
CREATE TRIGGER IF NOT EXISTS hz_stop_queue_insert BEFORE INSERT ON sub_queue
WHEN EXISTS(SELECT 1 FROM sub_meta WHERE k='hz_fence') BEGIN
  SELECT RAISE(ABORT,'queue writer retired');
END;
CREATE TRIGGER IF NOT EXISTS hz_queue_update AFTER UPDATE ON sub_queue BEGIN
  SELECT RAISE(ABORT,'queue writer retired') WHERE EXISTS(SELECT 1 FROM sub_meta WHERE k='hz_fence');
  UPDATE sub_meta SET v=v+1 WHERE k='hz_queue_revision';
END;
CREATE TRIGGER IF NOT EXISTS hz_queue_delete AFTER DELETE ON sub_queue BEGIN
  SELECT RAISE(ABORT,'queue writer retired') WHERE EXISTS(SELECT 1 FROM sub_meta WHERE k='hz_fence');
  UPDATE sub_meta SET v=v+1 WHERE k='hz_queue_revision';
END;
